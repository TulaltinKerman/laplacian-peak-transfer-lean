import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! The polynomial extrapolation step in Lemma 2.2. Independent Lean proof
that a degree-J polynomial with P(0)=1 cannot be uniformly tiny on the
interval [b/J²,b], for J ≥ 5. -/
open Polynomial
open scoped BigOperators
namespace PeakDotReview
noncomputable section

/-- A rationally certified explicit hyperbolic bound. -/
theorem cosh_nine_four_lt_five : Real.cosh (9/4:ℝ) < 5 := by
  have he1 : Real.exp 1 < (2.7183:ℝ) := by linarith [Real.exp_one_lt_d9]
  have h9 : (Real.exp 1)^9 < (19/2:ℝ)^4 := by
    calc
      _ < (2.7183:ℝ)^9 := by gcongr
      _ < _ := by norm_num
  have heq : (Real.exp (9/4:ℝ))^4 = (Real.exp 1)^9 := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
    norm_num
  have he : Real.exp (9/4:ℝ) < 19/2 := by
    by_contra! hb
    have hpow : (19/2:ℝ)^4 ≤ (Real.exp (9/4:ℝ))^4 := by gcongr
    rw [heq] at hpow
    linarith
  have hen : Real.exp (-(9/4:ℝ)) < 1/2 := by
    exact (Real.exp_lt_exp.mpr (by norm_num : -(9/4:ℝ) < -1)).trans Real.exp_neg_one_lt_half
  rw [Real.cosh_eq]
  linarith

/-- Explicit cosh identity for the exterior point of the affine interval. -/
theorem cosh_log_ratio_eq (j : ℝ) (hj : 1 < j) :
    Real.cosh (Real.log ((j+1)/(j-1))) = (j^2+1)/(j^2-1) := by
  have hp : 0 < (j+1)/(j-1) := div_pos (by linarith) (by linarith)
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hp]
  have hn : j-1 ≠ 0 := by linarith
  have hn' : j+1 ≠ 0 := by linarith
  have hsq : j^2-1 ≠ 0 := by nlinarith
  field_simp [hn,hn',hsq]
  ring

/-- The scaled logarithmic stretch is at most 9/4 for j ≥ 5. -/
theorem log_ratio_stretch (j : ℝ) (hj : 5 ≤ j) :
    0 ≤ j*Real.log ((j+1)/(j-1)) ∧
      j*Real.log ((j+1)/(j-1)) ≤ 9/4 := by
  have hjp : 0 < j := by linarith
  have hden : 0 < j-1 := by linarith
  have h1 : 0 < (j+1)/j := div_pos (by linarith) hjp
  have h2 : 0 < j/(j-1) := div_pos hjp hden
  have hratio : 1 ≤ (j+1)/(j-1) := (le_div_iff₀ hden).mpr (by linarith)
  have heq : (j+1)/(j-1) = ((j+1)/j)*(j/(j-1)) := by field_simp [hjp.ne',hden.ne']
  refine ⟨mul_nonneg hjp.le (Real.log_nonneg hratio),?_⟩
  rw [heq, Real.log_mul h1.ne' h2.ne', mul_add]
  have hlog1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h1) hjp.le
  have hlog2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h2) hjp.le
  have he1 : j*((j+1)/j-1) = 1 := by field_simp [hjp.ne']; ring
  have he2 : j*(j/(j-1)-1) = j/(j-1) := by field_simp [hden.ne']; ring
  rw [he1] at hlog1
  rw [he2] at hlog2
  have hb : j/(j-1) ≤ 5/4 := (div_le_iff₀ hden).mpr (by linarith)
  linarith

/-- Chebyshev amplification at the exterior point is strictly below five. -/
theorem chebyshevWindowFactor (J : ℕ) (hJ : 5 ≤ J) :
    (Polynomial.Chebyshev.T ℝ (J:ℤ)).eval (((J:ℝ)^2+1)/((J:ℝ)^2-1)) < 5 := by
  have hJr : (5:ℝ) ≤ J := by exact_mod_cast hJ
  have hJ1 : (1:ℝ) < J := by linarith
  rw [← cosh_log_ratio_eq (J:ℝ) hJ1, Polynomial.Chebyshev.T_real_cosh]
  push_cast
  have h := log_ratio_stretch (J:ℝ) hJr
  have hb : Real.cosh ((J:ℝ)*Real.log (((J:ℝ)+1)/((J:ℝ)-1))) ≤ Real.cosh (9/4) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg h.1, abs_of_nonneg (by norm_num : 0 ≤ (9/4:ℝ))]
    exact h.2
  exact hb.trans_lt cosh_nine_four_lt_five

/-- Affine Chebyshev extrapolation: degree ≤J, constant coefficient one,
    positive interval [b/J²,b], implies an absolute value at least 1/5. -/
theorem polynomialWindow (J : ℕ) (hJ : 5 ≤ J) (b : ℝ) (hb : 0 < b)
    (P : ℝ[X]) (hdeg : P.natDegree ≤ J) (hP0 : P.eval 0 = 1) :
    ∃ x ∈ Set.Icc (b/(J:ℝ)^2) b, (1/5:ℝ) ≤ |P.eval x| := by
  classical
  let j : ℝ := J
  let a : ℝ := b/j^2
  have hj : 5 ≤ j := by dsimp [j]; exact_mod_cast hJ
  have hjp : 0 < j := by linarith
  have hjsq : 0 < j^2 := sq_pos_of_pos hjp
  have ha : 0 < a := div_pos hb hjsq
  have hsq1 : 1 < j^2 := by nlinarith [sq_nonneg (j-5)]
  have hab : a < b := (div_lt_iff₀ hjsq).mpr (by simpa using mul_lt_mul_of_pos_left hsq1 hb)
  let Q : ℝ[X] := C 5 * P.comp (C ((a+b)/2)-C ((b-a)/2)*X)
  have hinner : (C ((a+b)/2)-C ((b-a)/2)*X : ℝ[X]).natDegree ≤ 1 := by
    refine (natDegree_sub_le_of_le (m := 1) (n := 1) ?_ ?_).trans (by simp)
    · simp
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hQdeg : Q.natDegree ≤ J := by
    dsimp [Q]
    apply natDegree_mul_le.trans
    simp only [natDegree_C,zero_add]
    calc
      _ ≤ P.natDegree * (C ((a+b)/2)-C ((b-a)/2)*X : ℝ[X]).natDegree := natDegree_comp_le
      _ ≤ J*1 := Nat.mul_le_mul hdeg hinner
      _ = J := by simp
  have hQeval (x : ℝ) : Q.eval x = 5*P.eval ((a+b)/2-(b-a)/2*x) := by simp [Q]
  by_contra! hnone
  have hQbnd : ∀ x ∈ Set.Icc (-1:ℝ) 1, |Q.eval x| ≤ 1 := by
    intro x hx
    rw [hQeval,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (5:ℝ))]
    have hx' : (a+b)/2-(b-a)/2*x ∈ Set.Icc a b := by
      constructor <;> nlinarith [hx.1,hx.2,hab]
    have h := hnone _ hx'
    change |P.eval ((a+b)/2-(b-a)/2*x)| < 1/5 at h
    linarith
  let y := (j^2+1)/(j^2-1)
  have hys : 0 < j^2-1 := by nlinarith
  have hy : 1 ≤ y := (le_div_iff₀ hys).mpr (by linarith)
  have he : (a+b)/2-(b-a)/2*y = 0 := by
    dsimp [a,y]
    field_simp [hjp.ne',hys.ne']; ring
  have hQy : Q.eval y = 5 := by rw [hQeval,he,hP0,mul_one]
  have hQdegree : Q.degree ≤ (J:WithBot ℕ) := le_trans degree_le_natDegree (by exact_mod_cast hQdeg)
  have hcomp := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hy hQdegree hQbnd
  simp only [Function.iterate_zero, id_eq] at hcomp
  rw [hQy] at hcomp
  have hfactor := chebyshevWindowFactor J hJ
  change (Polynomial.Chebyshev.T ℝ (J:ℤ)).eval y < 5 at hfactor
  linarith

#print axioms cosh_nine_four_lt_five
#print axioms cosh_log_ratio_eq
#print axioms log_ratio_stretch
#print axioms chebyshevWindowFactor
#print axioms polynomialWindow
end
end PeakDotReview
