import PolynomialTail
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Scalar positive heat spectral window, Lemma 2.2. Finite integral support
with normalized zero coefficient is explicit; matrix positivity and exact
spectral representation are separate bridges. -/
open scoped BigOperators
open Set MeasureTheory intervalIntegral
namespace PeakDotReview
noncomputable section

def spectralHeat (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ s, c j*Real.exp (-(j:ℝ)*t)

def avgFactor (T : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else (1-Real.exp (-(j:ℝ)*T))/((j:ℝ)*T)

/-- Averaging a positive frequency never enlarges its coefficient. -/
theorem avgFactorUnit (T : ℝ) (hT : 0 < T) (j : ℕ) :
    0 ≤ avgFactor T j ∧ avgFactor T j ≤ 1 := by
  by_cases h : j=0
  · simp [avgFactor,h]
  · have hj : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero h
    have hpos : 0 < (j:ℝ)*T := mul_pos hj hT
    have he : Real.exp (-(j:ℝ)*T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have he' := Real.add_one_le_exp (-(j:ℝ)*T)
    rw [avgFactor,if_neg h]
    constructor
    · exact div_nonneg (by linarith) hpos.le
    · exact (div_le_one hpos).mpr (by linarith)

/-- Scalar exponential integral over an interval. -/
theorem integralExpMul (a b k : ℝ) (hk : k≠0) :
    (∫ x in a..b, Real.exp (k*x)) = (Real.exp (k*b)-Real.exp (k*a))/k := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp hk, integral_exp, smul_eq_mul]
  ring

/-- A time-window average of a single spectral term. -/
theorem avgTermIntegral (T t : ℝ) (hT : 0 < T) (j : ℕ) :
    (∫ x in t..t+T, Real.exp (-(j:ℝ)*x))/T = avgFactor T j *Real.exp (-(j:ℝ)*t) := by
  by_cases hj : j=0
  · subst j
    simp [avgFactor, hT.ne']
  · have hj' : (j:ℝ)≠0 := by exact_mod_cast hj
    rw [integralExpMul t (t+T) (-(j:ℝ)) (neg_ne_zero.mpr hj'), avgFactor, if_neg hj]
    rw [mul_add,Real.exp_add]
    field_simp [hj', hT.ne'] <;> ring

/-- The average over a finite exponential sum is its polynomial evaluation
    at exp(-t), with the averaged coefficients. -/
theorem spectralHeatAverage (s : Finset ℕ) (c : ℕ → ℝ) (T t : ℝ) (hT : 0 < T) :
    (∫ x in t..t+T, spectralHeat s c x)/T =
      finiteSeries s (fun j => c j*avgFactor T j) (Real.exp (-t)) := by
  unfold spectralHeat finiteSeries
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Real.exp_nat_mul]
    have he : (j:ℝ)*(-t) = -(j:ℝ)*t := by ring
    rw [he]
    have hterm := avgTermIntegral T t hT j
    calc
      _ = c j*((∫ x in t..t+T,Real.exp (-(j:ℝ)*x))/T) := by ring
      _ = _ := by rw [hterm]; ring
  · intro j hj
    apply Continuous.intervalIntegrable
    fun_prop

/-- The coefficient error condition needed by the positive polynomial window. -/
theorem heatTailSmall (N : ℝ) (hN : 5 ≤ N) (J : ℕ) (hJ : 3*Real.log N ≤ (J:ℝ)) :
    N*(Real.exp (-1))^J ≤ 1/25 := by
  have hNp : 0 < N := by linarith
  rw [← Real.exp_nat_mul]
  have he : Real.exp ((J:ℝ)*(-1)) ≤ Real.exp (-(3*Real.log N)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have heq : Real.exp (-(3*Real.log N)) = (N^3)⁻¹ := by
    rw [Real.exp_neg, show Real.exp (3*Real.log N) = N^3 from by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_nat_mul,Real.exp_log hNp]]
  rw [heq] at he
  calc
    _ ≤ N*(N^3)⁻¹ := mul_le_mul_of_nonneg_left he hNp.le
    _ = 1/N^2 := by field_simp [hNp.ne']
    _ ≤ _ := (div_le_div_iff₀ (sq_pos_of_pos hNp) (by norm_num : (0:ℝ)<25)).mpr (by nlinarith [sq_nonneg (N-5)])

/-- Main positive real-time window: J≥5 and J≥3 log N. Coefficients are normalized
    to c₀=1 (the manuscript uses n times the graph heat coefficients). -/
theorem positiveHeatWindow (s : Finset ℕ) (c : ℕ → ℝ) (N : ℝ) (hN : 5 ≤ N)
    (J : ℕ) (hJ : 5 ≤ J) (hJl : 3*Real.log N ≤ (J:ℝ))
    (h0 : 0 ∈ s) (hc0 : c 0 = 1) (hMass : ∑ j ∈ s, |c j| ≤ N)
    (hHeat : ∀ t ≥ 0, 0 ≤ spectralHeat s c t) :
    ∃ t ∈ Icc (1:ℝ) (1+2*Real.log (J:ℝ)),
      (1/7:ℝ) ≤ (∫ x in t..t+(1+2*Real.log (J:ℝ)),spectralHeat s c x)/(1+2*Real.log (J:ℝ)) := by
  let j : ℝ := J
  let T := 1+2*Real.log j
  let b := Real.exp (-1)
  have hj : 5 ≤ j := by dsimp [j]; exact_mod_cast hJ
  have hjp : 0 < j := by linarith
  have hjlog : 0 ≤ Real.log j := Real.log_nonneg (by linarith)
  have hT : 0 < T := by dsimp [T]; linarith
  have hb : 0 < b := Real.exp_pos _
  have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have ha : Real.exp (-T) = b/j^2 := by
    dsimp [T,b]
    rw [show -(1+2*Real.log j) = -1 + -(2*Real.log j) by ring,Real.exp_add, Real.exp_neg (2*Real.log j),
      show Real.exp (2*Real.log j) = j^2 from by rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hjp]]
    ring
  let c' : ℕ → ℝ := fun i => c i*avgFactor T i
  have hc0' : c' 0 = 1 := by simp [c',hc0,avgFactor]
  have hM' : ∑ i ∈ s, |c' i| ≤ N := by
    apply le_trans _ hMass
    apply Finset.sum_le_sum
    intro i hi
    have hh := avgFactorUnit T hT i
    simp only [c',abs_mul,abs_of_nonneg hh.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hh.2
  have hsmall : N*b^J ≤ 1/25 := heatTailSmall N hN J hJl
  have hnonneg (x : ℝ) (hx : x ∈ Icc (b/j^2) b) : 0 ≤ finiteSeries s c' x := by
    have hx0 : 0 < x := (div_pos hb (sq_pos_of_pos hjp)).trans_le hx.1
    let t := -Real.log x
    have ht : 0 ≤ t := by
      dsimp [t]
      exact neg_nonneg.mpr (Real.log_nonpos hx0.le (hx.2.trans hb1))
    have hExp : Real.exp (-t) = x := by dsimp [t]; rw [neg_neg,Real.exp_log hx0]
    rw [←hExp,←spectralHeatAverage s c T t hT]
    apply div_nonneg _ hT.le
    apply intervalIntegral.integral_nonneg (by linarith)
    intro r hr
    exact hHeat r (ht.trans hr.1)
  obtain ⟨x,hx,hval⟩ := positivePolynomialWindow s c' J hJ b N hb hb1 h0 hc0' hM' hsmall hnonneg
  have hx0 : 0 < x := (div_pos hb (sq_pos_of_pos hjp)).trans_le hx.1
  let t := -Real.log x
  have hExp : Real.exp (-t) = x := by dsimp [t]; rw [neg_neg,Real.exp_log hx0]
  have ht1 : 1 ≤ t := by
    have h := Real.exp_le_exp.mp (show Real.exp (-t) ≤ Real.exp (-1) from hExp ▸ hx.2)
    linarith
  have htT : t ≤ T := by
    have h : Real.exp (-T) ≤ Real.exp (-t) := by rw [ha,hExp]; exact hx.1
    have h' := Real.exp_le_exp.mp h
    linarith
  refine ⟨t, ⟨ht1,htT⟩,?_⟩
  change (1/7:ℝ) ≤ (∫ x in t..t+T, spectralHeat s c x)/T
  rw [spectralHeatAverage s c T t hT,hExp]
  exact hval

#print axioms avgFactorUnit
#print axioms integralExpMul
#print axioms avgTermIntegral
#print axioms spectralHeatAverage
#print axioms heatTailSmall
#print axioms positiveHeatWindow
end
end PeakDotReview
