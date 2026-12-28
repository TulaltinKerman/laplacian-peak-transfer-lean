import LayerEnergy
import Mathlib.Tactic

/-! Lemma 2.1 of the private Laplacian peak transfer research manuscript.
All graph geometry, the inverse, its positivity, and its ramp are included. -/
open scoped BigOperators
open Matrix
namespace PeakDotReview
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def shiftedLaplacian (σ : ℝ) : Matrix V V ℝ :=
  G.lapMatrix ℝ + Matrix.diagonal (fun _ : V => σ)

def scaledResolvent (σ : ℝ) (u : V) : V → ℝ :=
  (shiftedLaplacian G σ)⁻¹ *ᵥ Pi.single u σ

/-- L+σI is positive definite for every finite simple graph and σ>0. -/
theorem shiftedLaplacianPosDef (σ : ℝ) (hσ : 0 < σ) :
    (shiftedLaplacian G σ).PosDef := by
  unfold shiftedLaplacian
  exact Matrix.PosDef.posSemidef_add (G.posSemidef_lapMatrix ℝ) (Matrix.PosDef.diagonal (fun _ => hσ))

/-- The inverse-defined scaled resolvent solves the intended equation. -/
theorem scaledResolventEquation (σ : ℝ) (hσ : 0 < σ) (u x : V) :
    (G.lapMatrix ℝ *ᵥ scaledResolvent G σ u) x + σ*scaledResolvent G σ u x =
      if x=u then σ else 0 := by
  have hunit := (shiftedLaplacianPosDef G σ hσ).isUnit
  have hdet := (Matrix.isUnit_iff_isUnit_det (shiftedLaplacian G σ)).mp hunit
  have hvec : shiftedLaplacian G σ *ᵥ scaledResolvent G σ u = Pi.single u σ := by
    unfold scaledResolvent
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hh := congrFun hvec x
  unfold shiftedLaplacian at hh
  rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal] at hh
  simpa [Pi.single_apply,eq_comm] using hh

/-- Identify the scaled entry with σ times the true inverse corner. -/
theorem scaledResolventEntry (σ : ℝ) (u v : V) :
    scaledResolvent G σ u v = σ*((shiftedLaplacian G σ)⁻¹ v u) := by
  unfold scaledResolvent
  rw [Matrix.mulVec_single]
  simp [Matrix.col, mul_comm]

/-- The full ramp estimate for scaled solutions to the actual graph resolvent
    equations, with d=the graph distance. -/
theorem scaledGraphResolventCubic (f g : V → ℝ) (u v : V) (σ : ℝ)
    (hσ : 0 < σ) (hconn : G.Connected) (huv : u ≠ v)
    (hf : ∀ x, (G.lapMatrix ℝ *ᵥ f) x + σ*f x = (if x=u then σ else 0))
    (hg : ∀ x, (G.lapMatrix ℝ *ᵥ g) x + σ*g x = (if x=v then σ else 0)) :
    (σ*f v)*(G.dist u v : ℝ)^3 ≤ 4 := by
  classical
  let d := G.dist u v
  have hd : 0 < d := hconn.pos_dist_of_ne huv
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hd
  let ℓ := truncLayer G u d
  have hep : ℓ u = 0 ∧ ℓ v = d := truncLayerEndpoints G u v
  have hℓ (x : V) : ℓ x ≤ d := truncLayerBound G u d x
  have hstep (x y : V) (ha : G.Adj x y) : ℓ x ≤ ℓ y+1 ∧ ℓ y ≤ ℓ x+1 := truncLayerAdj G u d ha
  let s : V → ℝ := fun x => f x+g x
  have hfpos := scaledResolventPositive G f u σ hσ hconn hf
  have hgpos := scaledResolventPositive G g v σ hσ hconn hg
  have hspos (x : V) : 0 < s x := add_pos (hfpos x) (hgpos x)
  have hs (x : V) : 0 ≤ s x := (hspos x).le
  have htotal : ∑ x : V, s x = 2 := by
    simp only [s, Finset.sum_add_distrib]
    rw [scaledResolventMass G f u σ hσ hf, scaledResolventMass G g v σ hσ hg]
    norm_num
  let A := layerMass ℓ s
  have ha (i : ℕ) : 0 ≤ A i := layerMassNonnegative ℓ s hs i
  have ha' (i : ℕ) (hi : i ≤ d) : 0 < A i := layerMassPositive ℓ s hspos i
    (layerNonempty G ℓ u v d i hi hconn hep.1 hep.2 (fun x y h => (hstep x y h).2))
  let X : ℕ → ℝ := fun i => Real.sqrt (A i*A (i+1))
  let C := Finset.range d
  have hC : C.Nonempty := ⟨0,Finset.mem_range.mpr hd⟩
  have hX : ∀ i ∈ C, 0 < X i := by
    intro i hi
    have hi' : i < d := Finset.mem_range.mp hi
    exact Real.sqrt_pos_of_pos (mul_pos (ha' i (by omega)) (ha' (i+1) (by omega)))
  have hXsum : ∑ i ∈ C, X i ≤ 2 := by
    have h := adjacentMassSum A d ha
    change (∑ i ∈ C, X i) ≤ ∑ i ∈ Finset.range (d+1), A i at h
    rw [show (∑ i ∈ Finset.range (d+1), A i) = 2 by
      rw [show (∑ i ∈ Finset.range (d+1), A i) = ∑ x : V, s x from layerMassTotal ℓ s d hℓ,htotal]] at h
    exact h
  let w : ℕ → ℝ := fun i => ((X i)⁻¹^2)/(∑ j ∈ C, (X j)⁻¹^2)
  have hwsum : ∑ i ∈ C, w i = 1 := rampSumOne C X hX hC
  let q := layerRamp ℓ w
  have hq : q u = 1 ∧ q v = 0 := layerRampEndpoints ℓ w u v d hep.1 hep.2 hwsum
  have hgraph := graphRampEnergyBound G ℓ s w d hs hℓ hstep
  have henergy := rampEnergyBound C X 2 hX hC hXsum
  have hmatch : ∑ i ∈ C, A i*A (i+1)*(w i)^2 = ∑ i ∈ C, (X i)^2*(w i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show (X i)^2 = A i*A (i+1) from Real.sq_sqrt (mul_nonneg (ha i) (ha (i+1)))]
  have henergy' : ∑ i ∈ C, (X i)^2*(w i)^2 ≤ 4/(d:ℝ)^3 := by
    change (∑ i ∈ C, (X i)^2*(((X i)⁻¹^2)/(∑ j ∈ C, (X j)⁻¹^2))^2) ≤ 4/(d:ℝ)^3
    norm_num at henergy
    simpa [C] using henergy
  change (σ*f v)*(d:ℝ)^3 ≤ 4
  apply graphResolventRampBound G f g q u v σ d hσ hdr hconn hf hg hq.1 hq.2
  exact hgraph.trans (hmatch.le.trans henergy')

/-- **Lemma 2.1:** for all finite simple connected graphs and distinct vertices,
    σ²[(L+σI)⁻¹]ᵥᵤ d(u,v)³ ≤ 4. No peak-transfer assumption is needed. -/
theorem graphResolventCubic (σ : ℝ) (hσ : 0 < σ) (hconn : G.Connected)
    (u v : V) (huv : u ≠ v) :
    σ^2*((shiftedLaplacian G σ)⁻¹ v u)*(G.dist u v : ℝ)^3 ≤ 4 := by
  have h := scaledGraphResolventCubic G (scaledResolvent G σ u) (scaledResolvent G σ v)
    u v σ hσ hconn huv (scaledResolventEquation G σ hσ u) (scaledResolventEquation G σ hσ v)
  rw [scaledResolventEntry G σ u v] at h
  calc
    _ = (σ*(σ*((shiftedLaplacian G σ)⁻¹ v u)))*(G.dist u v:ℝ)^3 := by ring
    _ ≤ 4 := h

#print axioms shiftedLaplacianPosDef
#print axioms scaledResolventEquation
#print axioms scaledResolventEntry
#print axioms scaledGraphResolventCubic
#print axioms graphResolventCubic
end
end PeakDotReview
