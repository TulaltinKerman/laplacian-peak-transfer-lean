import GraphSupportArithmetic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! Rational moments determine the sum of distinct active frequencies.
For m distinct points with nonzero weights, H₀=Vᵀ diag(c) V and
H₁=Vᵀ diag(c r) V are moment matrices. Invertibility gives
tr(H₀⁻¹ H₁)=sum r. If the moments are rational, so is that trace.
This avoids any Galois or reduced rational-function denominator argument. -/
open scoped BigOperators
open Matrix
namespace PeakDotReview
noncomputable section

theorem weightedVandermondeEntry {m : ℕ} (r c : Fin m → ℝ) (i j : Fin m) :
    ((Matrix.vandermonde r)ᵀ * Matrix.diagonal c * Matrix.vandermonde r) i j =
      ∑ k : Fin m, c k*(r k)^((i:ℕ)+(j:ℕ)) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,Matrix.vandermonde_apply,pow_add]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem rationalMomentTrace {m : ℕ} (r c : Fin m → ℝ) (hr : Function.Injective r)
    (hc : ∀ i, c i≠0) (a : ℕ→ℚ)
    (hMom : ∀ k : ℕ, (a k:ℝ)=∑ i : Fin m,c i*(r i)^k) :
    ∃ q : ℚ, (∑ i : Fin m,r i)=(q:ℝ) := by
  let W := Matrix.vandermonde r
  let D := Matrix.diagonal c
  let E := Matrix.diagonal r
  let H : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => a ((i:ℕ)+(j:ℕ))
  let K : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => a ((i:ℕ)+(j:ℕ)+1)
  let ϕ : ℚ →+* ℝ := Rat.castHom ℝ
  have hw : IsUnit W := by
    apply (Matrix.isUnit_iff_isUnit_det W).mpr
    exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hr)
  have hwDet := (Matrix.isUnit_iff_isUnit_det W).mp hw
  have hd : IsUnit D := by
    apply Matrix.isUnit_diagonal.mpr
    exact Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (hc i))
  have hH : H.map ϕ = Wᵀ*D*W := by
    ext i j
    change (a ((i:ℕ)+(j:ℕ)):ℝ)=_
    rw [hMom,weightedVandermondeEntry]
  have hK : K.map ϕ = Wᵀ*Matrix.diagonal (fun i=>c i*r i)*W := by
    ext i j
    change (a ((i:ℕ)+(j:ℕ)+1):ℝ)=_
    rw [hMom,weightedVandermondeEntry]
    apply Finset.sum_congr rfl
    intro k hk
    rw [pow_succ]
    ring
  have hwT : IsUnit Wᵀ := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_transpose]
    exact hwDet
  have hunitH : IsUnit (H.map ϕ) := by
    rw [hH]
    exact (hwT.mul hd).mul hw
  have hdetMap := (Matrix.isUnit_iff_isUnit_det (H.map ϕ)).mp hunitH
  have hdetH : IsUnit H.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hd' : (H.map ϕ).det = 0 := by
      change (ϕ.mapMatrix H).det = 0
      rw [← RingHom.map_det, hz, map_zero]
    exact (isUnit_iff_ne_zero.mp hdetMap) hd'
  let B := W⁻¹*E*W
  have hB : H.map ϕ * B = K.map ϕ := by
    rw [hH,hK]
    dsimp [B]
    calc
      _ = Wᵀ * D * (W*W⁻¹) * E * W := by noncomm_ring
      _ = Wᵀ * (D*E) * W := by rw [Matrix.mul_nonsing_inv _ hwDet,mul_one,mul_assoc (Wᵀ) D E]
      _ = _ := by rw [Matrix.diagonal_mul_diagonal]
  let P := H⁻¹*K
  have hP : H*P=K := by dsimp [P]; rw [← mul_assoc,Matrix.mul_nonsing_inv _ hdetH,one_mul]
  have hpMap := congrArg (fun M : Matrix (Fin m) (Fin m) ℚ => M.map ϕ) hP
  rw [Matrix.map_mul] at hpMap
  have hPB : P.map ϕ = B := by
    have hh := congrArg (fun M => (H.map ϕ)⁻¹*M) (hpMap.trans hB.symm)
    simpa only [← mul_assoc,Matrix.nonsing_inv_mul _ hdetMap,one_mul] using hh
  have htr : Matrix.trace B = ∑ i : Fin m,r i := by
    dsimp [B]
    rw [Matrix.trace_mul_cycle,Matrix.mul_nonsing_inv _ hwDet,one_mul,Matrix.trace_diagonal]
  refine ⟨Matrix.trace P,?_⟩
  rw [← htr,← hPB,← AddMonoidHom.map_trace]
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem graphIntegerMoments (u v : V) (k : ℕ) :
    ((G.lapMatrix ℤ ^ k) v u:ℝ) =
      ∑ r ∈ graphJointSupport G u v, graphSpectralCoeff G u v r*r^k := by
  have h := Matrix.map_pow (G.lapMatrix ℤ) (Int.castRingHom ℝ) k
  rw [graphLaplacianIntMap G] at h
  have he := congrFun (congrFun h v) u
  change ((G.lapMatrix ℤ ^ k) v u:ℝ) = (G.lapMatrix ℝ ^ k) v u at he
  rw [he, graphLaplacianSpectral G, graphSpectralMatrixPow G,graphSpectralMatrixEntry G,
    graphSpectralGrouping G u v]

theorem graphJointTraceRational (u v : V) :
    ∃ q : ℚ, (∑ r ∈ graphJointSupport G u v,r)=(q:ℝ) := by
  let S := graphJointSupport G u v
  let e := S.equivFin.symm
  let r : Fin S.card → ℝ := fun i => (e i:ℝ)
  let c : Fin S.card → ℝ := fun i => graphSpectralCoeff G u v (r i)
  have hr : Function.Injective r := by
    intro i j h
    exact e.injective (Subtype.ext h)
  have hc (i : Fin S.card) : c i≠0 := (Finset.mem_filter.mp (e i).property).2
  have hsum (f : ℝ→ℝ) : (∑ i : Fin S.card, f (r i)) = ∑ x ∈ S,f x := by
    calc
      _ = ∑ x : S, f x := e.sum_comp (fun x : S => f x)
      _ = _ := by simpa only [Finset.attach_eq_univ] using Finset.sum_attach S f
  let a : ℕ→ℚ := fun k => ((G.lapMatrix ℤ ^ k) v u:ℚ)
  have hm (k : ℕ) : (a k:ℝ) = ∑ i : Fin S.card,c i*(r i)^k := by
    dsimp [a,c]
    rw [hsum (fun x=>graphSpectralCoeff G u v x*x^k)]
    push_cast
    exact graphIntegerMoments G u v k
  obtain ⟨q,hq⟩ := rationalMomentTrace r c hr hc a hm
  exact ⟨q,(hsum id).symm.trans hq⟩

theorem graphExactPeakIntegralSupport (hconn : G.Connected) (u v : V)
    (huv : u≠v) (t : ℝ) (ht : 0<t) (hpeak : graphExactPeak G u v t) :
    graphIntegerSupport G u v 1 :=
  graphExactPeakIntegralIfTraceRational G hconn u v huv t ht hpeak (graphJointTraceRational G u v)

theorem graphExactPeakSizeExplicit (hconn : G.Connected) (u v : V)
    (hd : 4≤G.dist u v) (t : ℝ) (ht : 0<t) (hpeak : graphExactPeak G u v t) :
    (G.dist u v:ℝ)^3 /
      (28*Real.exp 2*(1+2*Real.log (1+9*Real.log (G.dist u v:ℝ)))) ≤ (Fintype.card V:ℝ) := by
  have huv : u≠v := by intro he; subst v; simp at hd
  exact graphIntegralSupportExplicit G hconn u v hd (graphExactPeakIntegralSupport G hconn u v huv t ht hpeak)

#print axioms weightedVandermondeEntry
#print axioms rationalMomentTrace
#print axioms graphIntegerMoments
#print axioms graphJointTraceRational
#print axioms graphExactPeakIntegralSupport
#print axioms graphExactPeakSizeExplicit
end
end PeakDotReview
