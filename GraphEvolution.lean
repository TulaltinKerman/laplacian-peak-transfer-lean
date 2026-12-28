import RationalMomentTrace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic

/-! Identify the spectral definition of exact peak transfer with the actual
matrix exponential exp(i t L) of the unweighted combinatorial Laplacian.
This is the convention used by Osborne–Houck. -/
open scoped BigOperators
open Matrix
namespace PeakDotReview
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def graphComplexQ : Matrix V V ℂ := (graphQ G).map Complex.ofRealHom

theorem graphComplexQProd : graphComplexQ G * (graphComplexQ G)ᵀ = 1 := by
  have h := congrArg (fun M : Matrix V V ℝ => M.map Complex.ofRealHom) (graphQOrthogonal G)
  have hm : (1:Matrix V V ℝ).map Complex.ofRealHom = 1 := by
    ext i j
    by_cases he : i=j <;> simp [Matrix.one_apply,he]
  simpa only [Matrix.map_mul,hm,graphComplexQ,Matrix.transpose_map] using h

theorem graphComplexQProd' : (graphComplexQ G)ᵀ * graphComplexQ G = 1 := by
  have h := congrArg (fun M : Matrix V V ℝ => M.map Complex.ofRealHom) (graphQOrthogonal' G)
  have hm : (1:Matrix V V ℝ).map Complex.ofRealHom = 1 := by
    ext i j
    by_cases he : i=j <;> simp [Matrix.one_apply,he]
  simpa only [Matrix.map_mul,hm,graphComplexQ,Matrix.transpose_map] using h

theorem graphLaplacianComplexMap :
    (G.lapMatrix ℝ).map Complex.ofRealHom = G.lapMatrix ℂ := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [SimpleGraph.lapMatrix,SimpleGraph.degMatrix,SimpleGraph.adjMatrix,Matrix.map_apply]
  · simp [SimpleGraph.lapMatrix,SimpleGraph.degMatrix,SimpleGraph.adjMatrix,Matrix.map_apply,h,Matrix.diagonal_apply_ne]
    split <;> norm_num

theorem graphComplexLaplacianSpectral :
    G.lapMatrix ℂ = graphComplexQ G * Matrix.diagonal (fun i => (graphEigenvalue G i:ℂ)) * (graphComplexQ G)ᵀ := by
  have h := congrArg (fun M : Matrix V V ℝ => M.map Complex.ofRealHom) (graphLaplacianSpectral G)
  rw [graphLaplacianComplexMap G] at h
  simpa [graphSpectralMatrix,graphComplexQ,Matrix.map_mul,Matrix.transpose_map,Matrix.diagonal_map] using h

theorem graphComplexShiftSpectral (s : ℂ) :
    s • G.lapMatrix ℂ =
      graphComplexQ G * Matrix.diagonal (fun i => s*(graphEigenvalue G i:ℂ)) * (graphComplexQ G)ᵀ := by
  rw [graphComplexLaplacianSpectral G]
  rw [← smul_mul_assoc,← mul_smul_comm,← Matrix.diagonal_smul]
  rfl

theorem graphComplexEvolutionSpectral (s : ℂ) :
    NormedSpace.exp (s • G.lapMatrix ℂ) =
      graphComplexQ G * Matrix.diagonal (fun i => Complex.exp (s*(graphEigenvalue G i:ℂ))) * (graphComplexQ G)ᵀ := by
  let Q := graphComplexQ G
  have hunit : IsUnit Q := ⟨⟨Q,Qᵀ,graphComplexQProd G,graphComplexQProd' G⟩,rfl⟩
  have hInv : Q⁻¹=Qᵀ := Matrix.inv_eq_right_inv (graphComplexQProd G)
  rw [graphComplexShiftSpectral G]
  change NormedSpace.exp (Q*Matrix.diagonal (fun i => s*(graphEigenvalue G i:ℂ))*Qᵀ) = _
  rw [← hInv,Matrix.exp_conj Q _ hunit,Matrix.exp_diagonal,Pi.exp_def,← Complex.exp_eq_exp_ℂ,hInv]

theorem graphComplexEvolutionEntry (s : ℂ) (u v : V) :
    NormedSpace.exp (s • G.lapMatrix ℂ) v u =
      ∑ i : V, (graphQ G v i:ℂ)*(graphQ G u i:ℂ)*Complex.exp (s*(graphEigenvalue G i:ℂ)) := by
  rw [graphComplexEvolutionSpectral G,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,graphComplexQ,Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change (graphQ G v i:ℂ)*_*(graphQ G u i:ℂ)=_
  ring

theorem graphComplexGrouping (u v : V) (f : ℝ→ℂ) :
    (∑ r ∈ graphJointSupport G u v, (graphSpectralCoeff G u v r:ℂ)*f r) =
      ∑ i : V, (graphQ G v i:ℂ)*(graphQ G u i:ℂ)*f (graphEigenvalue G i) := by
  simp_rw [← Complex.ofReal_mul]
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_zero,add_zero]
    exact graphSpectralGrouping G u v (fun r => (f r).re)
  · simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,mul_zero]
    exact graphSpectralGrouping G u v (fun r => (f r).im)

theorem graphEvolutionPeakEquivalent (u v : V) (t : ℝ) :
    graphExactPeak G u v t ↔
      ‖NormedSpace.exp (((t:ℂ)*Complex.I) • G.lapMatrix ℂ) v u‖ =
        ∑ r ∈ graphJointSupport G u v, |graphSpectralCoeff G u v r| := by
  rw [graphComplexEvolutionEntry G,← graphComplexGrouping G u v (fun r => Complex.exp (((t:ℂ)*Complex.I)*(r:ℂ)))]
  unfold graphExactPeak graphPeakTerm
  have hz (r : ℝ) : ((t*r:ℝ):ℂ)*Complex.I = ((t:ℂ)*Complex.I)*(r:ℂ) := by push_cast; ring
  simp_rw [hz]

/-- The machine-checked universal size bound in terms of the actual
continuous-time graph evolution. No unproved graph spectral assumptions. -/
theorem exactLaplacianPeakVertexBound (hconn : G.Connected) (u v : V)
    (hd : 4≤G.dist u v) (t : ℝ) (ht : 0<t)
    (hpeak : ‖NormedSpace.exp (((t:ℂ)*Complex.I) • G.lapMatrix ℂ) v u‖ =
      ∑ r ∈ graphJointSupport G u v, |graphSpectralCoeff G u v r|) :
    (G.dist u v:ℝ)^3 /
      (28*Real.exp 2*(1+2*Real.log (1+9*Real.log (G.dist u v:ℝ)))) ≤ (Fintype.card V:ℝ) :=
  graphExactPeakSizeExplicit G hconn u v hd t ht ((graphEvolutionPeakEquivalent G u v t).mpr hpeak)

#print axioms graphComplexQProd
#print axioms graphComplexQProd'
#print axioms graphLaplacianComplexMap
#print axioms graphComplexLaplacianSpectral
#print axioms graphComplexShiftSpectral
#print axioms graphComplexEvolutionSpectral
#print axioms graphComplexEvolutionEntry
#print axioms graphComplexGrouping
#print axioms graphEvolutionPeakEquivalent
#print axioms exactLaplacianPeakVertexBound
end
end PeakDotReview
