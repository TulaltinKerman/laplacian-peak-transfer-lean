import GraphSpectralInverse
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! Positivity of the actual graph heat kernel in its spectral expansion.
Using a nonnegative shift bI−L, the real exponential series is termwise
entrywise nonnegative; no sign assumption on mixed spectral coefficients. -/
open scoped BigOperators
open Matrix
namespace PeakDotReview
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem graphSpectralMatrixPow (f : V → ℝ) (k : ℕ) :
    graphSpectralMatrix G f ^ k = graphSpectralMatrix G (fun i => f i ^ k) := by
  induction k with
  | zero => simp [graphSpectralMatrixOne G]
  | succ k ih =>
    rw [pow_succ,ih,graphSpectralMatrixMul G]
    simp only [pow_succ]

theorem graphSpectralMatrixScale (t : ℝ) (f : V → ℝ) :
    graphSpectralMatrix G (fun i => t*f i) = t • graphSpectralMatrix G f := by
  ext v u
  rw [Matrix.smul_apply, smul_eq_mul,graphSpectralMatrixEntry G,graphSpectralMatrixEntry G, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem graphSpectralMatrixSub (f g : V → ℝ) :
    graphSpectralMatrix G (fun i => f i-g i) = graphSpectralMatrix G f-graphSpectralMatrix G g := by
  ext v u
  rw [Matrix.sub_apply,graphSpectralMatrixEntry G,graphSpectralMatrixEntry G,graphSpectralMatrixEntry G,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem graphHeatShiftNonnegative (b : ℝ) (hb : ∀ x : V, (G.degree x:ℝ)≤b) (u v : V) :
    0 ≤ graphSpectralMatrix G (fun i => b-graphEigenvalue G i) u v := by
  rw [graphSpectralMatrixSub G,graphSpectralMatrixConst G,← graphLaplacianSpectral G]
  simp only [SimpleGraph.lapMatrix,SimpleGraph.degMatrix,Matrix.sub_apply]
  by_cases huv : u=v
  · subst v
    simp [SimpleGraph.adjMatrix, hb u]
  · simp [Matrix.diagonal_apply_ne _ huv,SimpleGraph.adjMatrix]
    split <;> norm_num

theorem matrixPowEntryNonnegative (A : Matrix V V ℝ) (hA : ∀ i j,0≤A i j)
    (k : ℕ) (u v : V) : 0 ≤ (A^k) u v := by
  induction k generalizing u v with
  | zero => simp [Matrix.one_apply]; split <;> norm_num
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (ih u i) (hA i v))

theorem realExpSeriesSummable (x : ℝ) :
    Summable (fun k : ℕ => x^k/(k.factorial:ℝ)) :=
  (NormedSpace.expSeries_div_hasSum_exp x).summable

theorem graphSpectralExpNonnegative (f : V → ℝ)
    (hf : ∀ i j, 0≤graphSpectralMatrix G f i j) (u v : V) :
    0≤graphSpectralMatrix G (fun i => Real.exp (f i)) v u := by
  rw [graphSpectralMatrixEntry G]
  simp_rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div,
    ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum]
  · apply tsum_nonneg
    intro k
    have hpow := matrixPowEntryNonnegative (graphSpectralMatrix G f) hf k v u
    rw [graphSpectralMatrixPow G,graphSpectralMatrixEntry G] at hpow
    have hE : (∑ i : V, graphQ G v i * graphQ G u i * (f i^k/(k.factorial:ℝ))) =
        (∑ i : V, graphQ G v i * graphQ G u i * f i^k)/(k.factorial:ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hE]
    exact div_nonneg hpow (by positivity)
  · intro i hi
    exact (realExpSeriesSummable (f i)).mul_left _

theorem graphSpectralHeatNonnegative (t : ℝ) (ht : 0≤t) (u v : V) :
    0 ≤ ∑ i : V, graphQ G v i*graphQ G u i*Real.exp (-(graphEigenvalue G i)*t) := by
  let b : ℝ := G.maxDegree
  have hb (x : V) : (G.degree x:ℝ)≤b := by dsimp [b]; exact_mod_cast G.degree_le_maxDegree x
  let f : V → ℝ := fun i => t*(b-graphEigenvalue G i)
  have hf (i j : V) : 0≤graphSpectralMatrix G f i j := by
    dsimp [f]
    rw [graphSpectralMatrixScale G,Matrix.smul_apply,smul_eq_mul]
    exact mul_nonneg ht (graphHeatShiftNonnegative G b hb i j)
  have hp := graphSpectralExpNonnegative G f hf u v
  rw [graphSpectralMatrixEntry G] at hp
  have hE : (∑ i : V, graphQ G v i*graphQ G u i*Real.exp (-(graphEigenvalue G i)*t)) =
    Real.exp (-b*t)*(∑ i : V, graphQ G v i*graphQ G u i*Real.exp (f i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show -(graphEigenvalue G i)*t = -b*t+f i from by dsimp [f]; ring,Real.exp_add]
    ring
  rw [hE]
  exact mul_nonneg (Real.exp_pos _).le hp

#print axioms graphSpectralMatrixPow
#print axioms graphSpectralMatrixScale
#print axioms graphSpectralMatrixSub
#print axioms graphHeatShiftNonnegative
#print axioms matrixPowEntryNonnegative
#print axioms realExpSeriesSummable
#print axioms graphSpectralExpNonnegative
#print axioms graphSpectralHeatNonnegative
end
end PeakDotReview
