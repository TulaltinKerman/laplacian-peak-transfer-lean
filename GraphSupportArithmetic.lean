import GraphPeakPhase
import Mathlib.NumberTheory.Niven
import Mathlib.Tactic

/-! Algebraic integrality and the rational trace reduction. The remaining
hypothesis is that the sum of the active DISTINCT spectral values is
rational. It is not justified by integrality of the full spectrum alone. -/
open scoped BigOperators
open Matrix Polynomial
namespace PeakDotReview
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem graphLaplacianIntMap :
    (G.lapMatrix ℤ).map (Int.castRingHom ℝ) = G.lapMatrix ℝ := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [SimpleGraph.lapMatrix,SimpleGraph.degMatrix,SimpleGraph.adjMatrix,Matrix.map_apply]
  · simp [SimpleGraph.lapMatrix,SimpleGraph.degMatrix,SimpleGraph.adjMatrix,Matrix.map_apply,h,Matrix.diagonal_apply_ne]

theorem graphEigenvalueIntegral (i : V) : IsIntegral ℤ (graphEigenvalue G i) := by
  refine ⟨(G.lapMatrix ℤ).charpoly, Matrix.charpoly_monic _, ?_⟩
  rw [← Polynomial.eval_map]
  change ((G.lapMatrix ℤ).charpoly.map (Int.castRingHom ℝ)).eval (graphEigenvalue G i) = 0
  rw [← Matrix.charpoly_map,graphLaplacianIntMap G,
    (G.isHermitian_lapMatrix ℝ).charpoly_eq]
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [graphEigenvalue]

theorem graphJointIntegral (u v : V) {r : ℝ} (hr : r∈graphJointSupport G u v) : IsIntegral ℤ r := by
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).1
  exact he ▸ graphEigenvalueIntegral G i

theorem graphSupportCoeffSum (u v : V) (huv : u≠v) :
    (∑ r ∈ graphJointSupport G u v, graphSpectralCoeff G u v r) = 0 := by
  have h := graphSpectralGrouping G u v (fun _ => 1)
  simp only [mul_one] at h
  rw [graphRowDot G v u,if_neg huv.symm] at h
  exact h

theorem graphSupportSumPositive (hconn : G.Connected) (u v : V) (huv : u≠v) :
    0 < ∑ r ∈ graphJointSupport G u v,r := by
  have hnn (r : ℝ) (hr : r∈graphJointSupport G u v) : 0≤r := graphJointNonnegative G u v hr
  have hex : ∃ r ∈ graphJointSupport G u v, r≠0 := by
    by_contra! h
    have he : graphJointSupport G u v = {0} := by
      ext r
      simp only [Finset.mem_singleton]
      exact ⟨fun hr => h r hr, fun hr => hr ▸ graphZeroInSupport G hconn u v⟩
    have hsum := graphSupportCoeffSum G u v huv
    rw [he,Finset.sum_singleton] at hsum
    linarith [graphCoeffZeroPositive G hconn u v]
  obtain ⟨r,hr,hrnz⟩ := hex
  exact Finset.sum_pos' hnn ⟨r,hr,lt_of_le_of_ne (hnn r hr) (Ne.symm hrnz)⟩

theorem graphTraceRationalImpliesIntegralSupport (hconn : G.Connected) (u v : V)
    (huv : u≠v) (γ : ℝ) (hγ : 0<γ) (hS : graphIntegerSupport G u v γ)
    (hTrace : ∃ q : ℚ, (∑ r ∈ graphJointSupport G u v,r) = (q:ℝ)) :
    graphIntegerSupport G u v 1 := by
  obtain ⟨q,hq⟩ := hTrace
  let K : ℕ := ∑ r ∈ graphJointSupport G u v, graphIndex γ r
  have hK : 0< (K:ℝ) := by
    have he : γ*(K:ℝ) = ∑ r ∈ graphJointSupport G u v,r := by
      dsimp [K]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun r hr => graphIndexCorrect G u v γ hγ hS hr)
    have hp := graphSupportSumPositive G hconn u v huv
    rw [← he] at hp
    exact pos_of_mul_pos_right hp hγ.le
  have he : γ*(K:ℝ)=(q:ℝ) := by
    rw [← hq]
    dsimp [K]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun r hr => graphIndexCorrect G u v γ hγ hS hr)
  have hgam : γ = ((q/(K:ℚ):ℚ):ℝ) := by
    push_cast
    exact (eq_div_iff hK.ne').mpr he
  intro r hr
  have hrq : ∃ p : ℚ, r=(p:ℝ) := by
    refine ⟨q/(K:ℚ)*(graphIndex γ r:ℚ),?_⟩
    push_cast
    push_cast at hgam
    rw [← hgam,graphIndexCorrect G u v γ hγ hS hr]
  obtain ⟨k,hk⟩ := (IsIntegral.exists_int_iff_exists_rat (graphJointIntegral G u v hr)).mp hrq
  have hkn : 0≤k := by
    have h := graphJointNonnegative G u v hr
    rw [hk] at h
    exact_mod_cast h
  refine ⟨k.toNat,?_⟩
  rw [one_mul,hk]
  exact_mod_cast (Int.toNat_of_nonneg hkn).symm

theorem graphExactPeakIntegralIfTraceRational (hconn : G.Connected) (u v : V)
    (huv : u≠v) (t : ℝ) (ht : 0<t) (hpeak : graphExactPeak G u v t)
    (hTrace : ∃ q : ℚ, (∑ r ∈ graphJointSupport G u v,r)=(q:ℝ)) :
    graphIntegerSupport G u v 1 :=
  graphTraceRationalImpliesIntegralSupport G hconn u v huv (Real.pi/t)
    (div_pos Real.pi_pos ht) (graphPeakLattice G hconn u v t ht hpeak) hTrace

#print axioms graphLaplacianIntMap
#print axioms graphEigenvalueIntegral
#print axioms graphJointIntegral
#print axioms graphSupportCoeffSum
#print axioms graphSupportSumPositive
#print axioms graphTraceRationalImpliesIntegralSupport
#print axioms graphExactPeakIntegralIfTraceRational
end
end PeakDotReview
