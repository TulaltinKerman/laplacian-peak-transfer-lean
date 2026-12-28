import ChebyshevWindow
import Mathlib.Tactic

/-! Positive finite polynomial window with bounded coefficient mass. -/
open scoped BigOperators
open Polynomial
namespace PeakDotReview
noncomputable section

def finiteSeries (s : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
    ∑ j ∈ s, c j*x^j

def truncatedSeriesPolynomial (s : Finset ℕ) (c : ℕ → ℝ) (J : ℕ) : ℝ[X] :=
    ∑ j ∈ s.filter (fun j => j ≤ J), Polynomial.C (c j)*Polynomial.X^j

/-- The finite truncation is of degree at most J. -/
theorem truncatedSeriesDegree (s : Finset ℕ) (c : ℕ → ℝ) (J : ℕ) :
    (truncatedSeriesPolynomial s c J).natDegree ≤ J := by
  unfold truncatedSeriesPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_filter.mp hi).2

/-- Evaluation equals the truncated numerical sum. -/
theorem truncatedSeriesEval (s : Finset ℕ) (c : ℕ → ℝ) (J : ℕ) (x : ℝ) :
    (truncatedSeriesPolynomial s c J).eval x = ∑ j ∈ s.filter (fun j => j ≤ J), c j*x^j := by
  simp [truncatedSeriesPolynomial, Polynomial.eval_finsetSum]

/-- The truncation preserves the constant coefficient. -/
theorem truncatedSeriesAtZero (s : Finset ℕ) (c : ℕ → ℝ) (J : ℕ) (h0 : 0 ∈ s) :
    (truncatedSeriesPolynomial s c J).eval 0 = c 0 := by
  rw [truncatedSeriesEval]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hne
    simp [zero_pow hne]
  · intro hbad
    exact False.elim (hbad (Finset.mem_filter.mpr ⟨h0,Nat.zero_le J⟩))

/-- The absolute truncation error is bounded by M b^J on [0,b]. -/
theorem truncatedSeriesTail (s : Finset ℕ) (c : ℕ → ℝ) (J : ℕ) (x b M : ℝ)
    (hx0 : 0 ≤ x) (hxb : x ≤ b) (hb1 : b ≤ 1)
    (hM : ∑ j ∈ s, |c j| ≤ M) :
    |finiteSeries s c x-(truncatedSeriesPolynomial s c J).eval x| ≤ M*b^J := by
  classical
  rw [truncatedSeriesEval]
  unfold finiteSeries
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun j => j ≤ J) (fun j => c j*x^j)
  have htail : (∑ j ∈ s, c j*x^j)-(∑ j ∈ s.filter (fun j => j ≤ J), c j*x^j) =
      ∑ j ∈ s.filter (fun j => ¬ j ≤ J), c j*x^j := by linarith
  rw [htail]
  have hb0 : 0 ≤ b := hx0.trans hxb
  calc
    _ ≤ ∑ j ∈ s.filter (fun j => ¬ j ≤ J), |c j*x^j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s.filter (fun j => ¬ j ≤ J), |c j| * b^J := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : J ≤ j := by have := (Finset.mem_filter.mp hj).2; omega
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
      have hpow : b^j ≤ b^J := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj'
        rw [hk,pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hb0 _) (pow_le_one₀ hb0 hb1)
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hx0 hxb _).trans hpow) (abs_nonneg _)
    _ ≤ ∑ j ∈ s, |c j| * b^J := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun j _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hb0 _))
    _ = (∑ j ∈ s, |c j|)*b^J := by rw [Finset.sum_mul]
    _ ≤ M*b^J := mul_le_mul_of_nonneg_right hM (pow_nonneg hb0 _)

/-- If the series is nonnegative on the interval and the finite tail is
    sufficiently small, it must be at least 1/7 somewhere on the interval. -/
theorem positivePolynomialWindow (s : Finset ℕ) (c : ℕ → ℝ) (J : ℕ) (hJ : 5 ≤ J)
    (b M : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) (h0 : 0 ∈ s) (hc0 : c 0 = 1)
    (hM : ∑ j ∈ s, |c j| ≤ M) (hsmall : M*b^J ≤ 1/25)
    (hnonneg : ∀ x ∈ Set.Icc (b/(J:ℝ)^2) b, 0 ≤ finiteSeries s c x) :
    ∃ x ∈ Set.Icc (b/(J:ℝ)^2) b, (1/7:ℝ) ≤ finiteSeries s c x := by
  have hdeg := truncatedSeriesDegree s c J
  have he0 := (truncatedSeriesAtZero s c J h0).trans hc0
  obtain ⟨x,hx,habs⟩ := polynomialWindow J hJ b hb (truncatedSeriesPolynomial s c J) hdeg he0
  refine ⟨x,hx,?_⟩
  have hx0 : 0 ≤ x := (div_nonneg hb.le (sq_nonneg _)).trans hx.1
  have htail := (truncatedSeriesTail s c J x b M hx0 hx.2 hb1 hM).trans hsmall
  have hp := hnonneg x hx
  rcases le_abs.mp habs with h | h
  · have he := (abs_le.mp htail).1
    linarith
  · have he := (abs_le.mp htail).2
    linarith

#print axioms truncatedSeriesDegree
#print axioms truncatedSeriesEval
#print axioms truncatedSeriesAtZero
#print axioms truncatedSeriesTail
#print axioms positivePolynomialWindow
end
end PeakDotReview
