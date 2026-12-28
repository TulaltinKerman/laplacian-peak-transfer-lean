import GraphSpectralData
import Mathlib.Tactic

/-! Diagonal functional calculus for the actual real graph Laplacian:
the resolvent is the finite spectral sum. -/
open scoped BigOperators
open Matrix
namespace PeakDotReview
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def graphSpectralMatrix (f : V → ℝ) : Matrix V V ℝ :=
  graphQ G * Matrix.diagonal f * (graphQ G)ᵀ

theorem graphSpectralMatrixEntry (f : V → ℝ) (u v : V) :
    graphSpectralMatrix G f v u = ∑ i : V, graphQ G v i * graphQ G u i * f i := by
  unfold graphSpectralMatrix
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem graphLaplacianSpectral :
    G.lapMatrix ℝ = graphSpectralMatrix G (graphEigenvalue G) := by
  have h := (G.isHermitian_lapMatrix ℝ).spectral_theorem
  simpa [graphSpectralMatrix,graphQ,graphEigenvalue, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem graphSpectralMatrixOne : graphSpectralMatrix G (fun _ => 1) = 1 := by
  unfold graphSpectralMatrix
  simp [graphQOrthogonal G]

theorem graphSpectralMatrixAdd (f g : V → ℝ) :
    graphSpectralMatrix G (fun i => f i + g i) = graphSpectralMatrix G f + graphSpectralMatrix G g := by
  ext v u
  rw [Matrix.add_apply,graphSpectralMatrixEntry G,graphSpectralMatrixEntry G,graphSpectralMatrixEntry G,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem graphSpectralMatrixMul (f g : V → ℝ) :
    graphSpectralMatrix G f * graphSpectralMatrix G g =
    graphSpectralMatrix G (fun i => f i * g i) := by
  unfold graphSpectralMatrix
  rw [← mul_assoc, ← mul_assoc, mul_assoc (graphQ G * diagonal f) _ (graphQ G),
    graphQOrthogonal' G,mul_one, mul_assoc (graphQ G) (diagonal f), Matrix.diagonal_mul_diagonal]

theorem graphSpectralMatrixConst (σ : ℝ) :
    graphSpectralMatrix G (fun _ => σ) = Matrix.diagonal (fun _ => σ) := by
  ext v u
  rw [graphSpectralMatrixEntry G]
  simp_rw [← Finset.sum_mul]
  rw [graphRowDot G v u]
  by_cases h : v=u
  · simp [h]
  · simp [h]

theorem graphShiftedSpectral (σ : ℝ) :
    shiftedLaplacian G σ = graphSpectralMatrix G (fun i => graphEigenvalue G i + σ) := by
  rw [graphSpectralMatrixAdd G,graphSpectralMatrixConst G,← graphLaplacianSpectral G]
  rfl

theorem graphInverseSpectral (σ : ℝ) (hσ : 0<σ) :
    (shiftedLaplacian G σ)⁻¹ = graphSpectralMatrix G (fun i => (graphEigenvalue G i+σ)⁻¹) := by
  have hpos (i : V) : 0<graphEigenvalue G i+σ := add_pos_of_nonneg_of_pos (graphEigenNonnegative G i) hσ
  have hprod : shiftedLaplacian G σ * graphSpectralMatrix G (fun i => (graphEigenvalue G i+σ)⁻¹) = 1 := by
    rw [graphShiftedSpectral G σ,graphSpectralMatrixMul G]
    have h : (fun i => (graphEigenvalue G i+σ)*(graphEigenvalue G i+σ)⁻¹) = fun _ => (1:ℝ) := by
      funext i; exact mul_inv_cancel₀ (hpos i).ne'
    rw [h,graphSpectralMatrixOne G]
  have hdet := (Matrix.isUnit_iff_isUnit_det (shiftedLaplacian G σ)).mp (shiftedLaplacianPosDef G σ hσ).isUnit
  calc
    _ = (shiftedLaplacian G σ)⁻¹ * (shiftedLaplacian G σ * graphSpectralMatrix G (fun i => (graphEigenvalue G i+σ)⁻¹)) := by rw [hprod,mul_one]
    _ = _ := by rw [← mul_assoc,Matrix.nonsing_inv_mul _ hdet,one_mul]

theorem graphResolventSpectralEntry (σ : ℝ) (hσ : 0<σ) (u v : V) :
    (shiftedLaplacian G σ)⁻¹ v u = ∑ i : V, graphQ G v i * graphQ G u i / (graphEigenvalue G i+σ) := by
  rw [graphInverseSpectral G σ hσ,graphSpectralMatrixEntry G]
  simp_rw [div_eq_mul_inv]

#print axioms graphSpectralMatrixEntry
#print axioms graphLaplacianSpectral
#print axioms graphSpectralMatrixOne
#print axioms graphSpectralMatrixAdd
#print axioms graphSpectralMatrixMul
#print axioms graphSpectralMatrixConst
#print axioms graphShiftedSpectral
#print axioms graphInverseSpectral
#print axioms graphResolventSpectralEntry
end
end PeakDotReview
