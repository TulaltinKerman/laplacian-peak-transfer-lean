import ResolventCubic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-! Graph spectral bridge: real orthonormal eigenbasis, coefficient mass, and
normalization of the zero eigenspace for the actual combinatorial Laplacian. -/
open scoped BigOperators
open Matrix
namespace PeakDotReview
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def graphEigenvalue : V → ℝ := (G.isHermitian_lapMatrix ℝ).eigenvalues
def graphQ : Matrix V V ℝ := (G.isHermitian_lapMatrix ℝ).eigenvectorUnitary

theorem graphEigenNonnegative (i : V) : 0 ≤ graphEigenvalue G i :=
  (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg i

theorem graphEigenEquation (i : V) :
    G.lapMatrix ℝ *ᵥ (fun x => graphQ G x i) =
      fun x => graphEigenvalue G i * graphQ G x i := by
  funext x
  simpa [graphEigenvalue,graphQ,Matrix.IsHermitian.eigenvectorUnitary_apply,Pi.smul_apply,smul_eq_mul] using
    congrFun ((G.isHermitian_lapMatrix ℝ).mulVec_eigenvectorBasis i) x

theorem graphQOrthogonal : graphQ G * (graphQ G)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self (G.isHermitian_lapMatrix ℝ).eigenvectorUnitary
  simpa [graphQ,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem graphQOrthogonal' : (graphQ G)ᵀ * graphQ G = 1 := by
  have h := Unitary.coe_star_mul_self (G.isHermitian_lapMatrix ℝ).eigenvectorUnitary
  simpa [graphQ,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem graphRowDot (u v : V) :
    ∑ i : V, graphQ G u i * graphQ G v i = if u=v then 1 else 0 := by
  have h := congrFun (congrFun (graphQOrthogonal G) u) v
  simpa [Matrix.mul_apply,Matrix.one_apply] using h

theorem graphRowMass (u : V) : ∑ i : V, (graphQ G u i)^2 = 1 := by
  simpa [pow_two] using graphRowDot G u u

theorem graphSpectralMass (u v : V) :
    ∑ i : V, |graphQ G u i * graphQ G v i| ≤ 1 := by
  rw [show (∑ i : V, |graphQ G u i * graphQ G v i|) =
    ∑ i : V, |graphQ G u i| * |graphQ G v i| from by simp_rw [abs_mul]]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => |graphQ G u i|) (fun i => |graphQ G v i|)
  simpa [sq_abs, graphRowMass G] using h

theorem graphZeroEigenConstant (hconn : G.Connected) (i : V) (hi : graphEigenvalue G i=0) (u v : V) :
    graphQ G u i = graphQ G v i := by
  have h := graphEigenEquation G i
  rw [hi] at h
  have hzero : G.lapMatrix ℝ *ᵥ (fun x => graphQ G x i) = 0 := by
    funext x
    simpa using congrFun h x
  exact (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hzero) u v (hconn u v)

theorem graphNonzeroEigenSum (i : V) (hi : graphEigenvalue G i ≠ 0) :
    ∑ x : V, graphQ G x i = 0 := by
  have h := graphLaplacianSumZero G (fun x => graphQ G x i)
  rw [graphEigenEquation G i,← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left hi

theorem graphZeroEigenProjection (hconn : G.Connected) (u v : V) :
    (Fintype.card V:ℝ) * (∑ i ∈ Finset.univ.filter (fun i => graphEigenvalue G i=0),
      graphQ G u i * graphQ G v i) = 1 := by
  classical
  have hsum : ∑ i : V, graphQ G v i * (∑ x : V, graphQ G x i) = 1 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [graphRowDot]
    simp
  have hfactor (i : V) : graphQ G v i * (∑ x : V, graphQ G x i) =
    if graphEigenvalue G i=0 then (Fintype.card V:ℝ)*(graphQ G u i * graphQ G v i) else 0 := by
    by_cases hi : graphEigenvalue G i=0
    · rw [if_pos hi]
      have hconst (x : V) := graphZeroEigenConstant G hconn i hi x u
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    · rw [if_neg hi, graphNonzeroEigenSum G i hi, mul_zero]
  simp_rw [hfactor] at hsum
  rw [← Finset.sum_filter, ← Finset.mul_sum] at hsum
  exact hsum

#print axioms graphEigenNonnegative
#print axioms graphEigenEquation
#print axioms graphQOrthogonal
#print axioms graphQOrthogonal'
#print axioms graphRowDot
#print axioms graphRowMass
#print axioms graphSpectralMass
#print axioms graphZeroEigenConstant
#print axioms graphNonzeroEigenSum
#print axioms graphZeroEigenProjection
end
end PeakDotReview
