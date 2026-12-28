import HeatWindow
import Mathlib.Tactic

/-! The scalar positive heat window gives a lower bound on the rational
spectral resolvent at scale 1/(1+2 log J). The finite spectrum is explicit;
the graph spectral representation remains a separate bridge. -/
open scoped BigOperators
open Set MeasureTheory intervalIntegral
namespace PeakDotReview
noncomputable section

def weightedHeat (s : Finset ℕ) (c : ℕ → ℝ) (T t : ℝ) :=
  Real.exp (-(1/T)*t)*spectralHeat s c t

def normalizedResolventSum (s : Finset ℕ) (c : ℕ → ℝ) (T : ℝ) :=
  ∑ j ∈ s, c j/(1+(j:ℝ)*T)

theorem weightedHeatEq (s : Finset ℕ) (c : ℕ → ℝ) (T t : ℝ) :
    weightedHeat s c T t = ∑ j ∈ s, c j*Real.exp ( -((j:ℝ)+1/T)*t) := by
  unfold weightedHeat spectralHeat
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show -((j:ℝ)+1/T)*t = -(1/T)*t + -(j:ℝ)*t by ring,Real.exp_add]
  ring

theorem weightedHeatIntegrable (s : Finset ℕ) (c : ℕ → ℝ) (T : ℝ) (hT : 0<T) :
    IntegrableOn (weightedHeat s c T) (Ioi (0:ℝ)) := by
  rw [show weightedHeat s c T = (fun t => ∑ j ∈ s, c j*Real.exp (-((j:ℝ)+1/T)*t)) from funext (weightedHeatEq s c T)]
  apply integrable_finsetSum
  intro j hj
  apply Integrable.const_mul
  exact integrableOn_exp_mul_Ioi (a := -((j:ℝ)+1/T)) (neg_lt_zero.mpr (by positivity)) 0

theorem heatResolventIntegral (s : Finset ℕ) (c : ℕ → ℝ) (T : ℝ) (hT : 0<T) :
    (∫ t in Ioi (0:ℝ), weightedHeat s c T t) = T*normalizedResolventSum s c T := by
  simp_rw [weightedHeatEq]
  rw [MeasureTheory.integral_finsetSum]
  · unfold normalizedResolventSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [MeasureTheory.integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0]
    simp only [mul_zero,Real.exp_zero]
    have hpos : 0 < (j:ℝ)+1/T := by positivity
    have hpos' : 0 < 1+(j:ℝ)*T := by positivity
    field_simp [hT.ne',hpos.ne',hpos'.ne']
    <;> ring
  · intro j hj
    apply Integrable.const_mul
    exact integrableOn_exp_mul_Ioi (a := -((j:ℝ)+1/T)) (neg_lt_zero.mpr (by positivity)) 0

theorem weightedWindowLower (s : Finset ℕ) (c : ℕ → ℝ) (T t : ℝ)
    (hT : 0<T) (ht : 0<t) (htT : t≤T)
    (hHeat : ∀ x≥0, 0≤spectralHeat s c x) :
    Real.exp (-2)*(∫ x in t..t+T,spectralHeat s c x) ≤
      ∫ x in Ioi (0:ℝ),weightedHeat s c T x := by
  have hi : Continuous (spectralHeat s c) := by unfold spectralHeat; fun_prop
  have hw : Continuous (weightedHeat s c T) := by unfold weightedHeat; fun_prop
  have hm : (∫ x in t..t+T,Real.exp (-2)*spectralHeat s c x) ≤
      ∫ x in t..t+T,weightedHeat s c T x := by
    apply intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.mul hi).intervalIntegrable _ _) (hw.intervalIntegrable _ _)
    intro x hx
    have hx0 : 0≤x := ht.le.trans hx.1
    have hxe : x≤2*T := by linarith [hx.2]
    apply mul_le_mul_of_nonneg_right _ (hHeat x hx0)
    apply Real.exp_le_exp.mpr
    have he : x/T≤2 := (div_le_iff₀ hT).mpr (by linarith)
    calc
      (-2:ℝ) ≤ -(x/T) := by linarith
      _ = -(1/T)*x := by ring
  rw [intervalIntegral.integral_const_mul] at hm
  refine hm.trans ?_
  rw [intervalIntegral.integral_of_le (by linarith : t≤t+T)]
  apply setIntegral_mono_set (weightedHeatIntegrable s c T hT)
  · change ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ weightedHeat s c T x
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [] with x hx
    exact mul_nonneg (Real.exp_pos _).le (hHeat x hx.le)
  · exact Filter.Eventually.of_forall (fun x hx => ht.trans hx.1)

theorem scalarResolventLower (s : Finset ℕ) (c : ℕ → ℝ) (N : ℝ) (hN : 5≤N)
    (J : ℕ) (hJ : 5≤J) (hJl : 3*Real.log N≤(J:ℝ))
    (h0 : 0 ∈ s) (hc0 : c 0=1) (hMass : ∑ j ∈ s, |c j| ≤ N)
    (hHeat : ∀ t≥0,0≤spectralHeat s c t) :
    Real.exp (-2)/7 ≤ normalizedResolventSum s c (1+2*Real.log (J:ℝ)) := by
  let T := 1+2*Real.log (J:ℝ)
  have hJ' : (5:ℝ)≤J := by exact_mod_cast hJ
  have hT : 0<T := by dsimp [T]; linarith [Real.log_nonneg (by linarith : (1:ℝ)≤J)]
  obtain ⟨t,ht,havg⟩ := positiveHeatWindow s c N hN J hJ hJl h0 hc0 hMass hHeat
  have ht0 : 0<t := by linarith [ht.1]
  have hw := weightedWindowLower s c T t hT ht0 ht.2 hHeat
  rw [heatResolventIntegral s c T hT] at hw
  have hval : T/7 ≤ ∫ x in t..t+T,spectralHeat s c x := by
    have := (le_div_iff₀ hT).mp havg
    linarith
  have h := mul_le_mul_of_nonneg_left hval (Real.exp_pos (-2)).le
  have hh := h.trans hw
  have hhh : T*(Real.exp (-2)/7) ≤ T*normalizedResolventSum s c T := by linarith
  exact le_of_mul_le_mul_left hhh hT
#print axioms weightedHeatEq
#print axioms weightedHeatIntegrable
#print axioms heatResolventIntegral
#print axioms weightedWindowLower
#print axioms scalarResolventLower
end
end PeakDotReview
