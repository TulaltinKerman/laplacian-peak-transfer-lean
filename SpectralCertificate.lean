import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! Formalization of the finite-spectral-sum part of §§5–6 of the private
Laplacian peak transfer manuscript. The coefficients and phases are explicit
finite data. Graph realizability and decomposition into reducing eigenspaces
must be proved separately; they are not axioms or conclusions of this file. -/
open scoped BigOperators
open Finset
namespace PeakDotReview

noncomputable section

/-- The absolute coefficient sum is an upper bound at every unit phase. -/
theorem spectralBound {ι : Type*} (s : Finset ι) (c : ι → ℝ) (p : ι → ℂ)
    (hp : ∀ i ∈ s, ‖p i‖ = 1) :
    ‖∑ i ∈ s, p i * (c i : ℂ)‖ ≤ ∑ i ∈ s, |c i| := by
  calc
    _ ≤ ∑ i ∈ s, ‖p i * (c i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, |c i| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_mul, hp i hi, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- If every phase-corrected coefficient is its positive absolute value, the
    exact spectral peak is attained, rather than merely approached. -/
theorem alignedPeak {ι : Type*} (s : Finset ι) (c : ι → ℝ) (p : ι → ℂ)
    (h : ∀ i ∈ s, p i * (c i : ℂ) = (|c i| : ℝ)) :
    (∑ i ∈ s, p i * (c i : ℂ)) = ((∑ i ∈ s, |c i| : ℝ) : ℂ) ∧
    ‖∑ i ∈ s, p i * (c i : ℂ)‖ = ∑ i ∈ s, |c i| := by
  have he : (∑ i ∈ s, p i * (c i : ℂ)) = ((∑ i ∈ s, |c i| : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl h
  refine ⟨he, ?_⟩
  rw [he, Complex.norm_real, Real.norm_of_nonneg]
  positivity

/-- Equal frequencies from different reducing summands cannot cancel if all
    phased contributions agree with their respective absolute values. -/
theorem coincidentNoCancellation {κ : Type*} (s : Finset κ) (c : κ → ℝ) (p : ℂ)
    (hp : ‖p‖ = 1) (h : ∀ i ∈ s, p * (c i : ℂ) = (|c i| : ℝ)) :
    |∑ i ∈ s, c i| = ∑ i ∈ s, |c i| := by
  have he : p * ((∑ i ∈ s, c i : ℝ) : ℂ) = ((∑ i ∈ s, |c i| : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl h
  have hn := congrArg norm he
  rw [norm_mul, hp, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
  exact hn

/-- Summand-wise phase alignment implies phase alignment of the combined
    coefficient at the *same* eigenvalue. -/
theorem addAligned {κ : Type*} (s : Finset κ) (c : κ → ℝ) (p : ℂ)
    (hp : ‖p‖ = 1) (h : ∀ i ∈ s, p * (c i : ℂ) = (|c i| : ℝ)) :
    p * ((∑ i ∈ s, c i : ℝ) : ℂ) = (|∑ i ∈ s, c i| : ℝ) := by
  rw [coincidentNoCancellation s c p hp h]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl h

/-- Abstract two-signal coefficient sum, including the layer-constant sector.
    This is the exact algebraic amplitude formula conditional on graph
    realization and sector transfer, which are not proved here. -/
theorem twoSignalFormula (k N BF : ℝ) (hk : k ≠ 0) :
    (1 - 1/k) + (1 - 1/k)/k + BF/N = 1 - 1/k^2 + BF/N := by
  field_simp [hk]; ring

/-- Once the amplitude formula is established by an actual graph, its deficit
    is strictly positive under N > k², and it has the advertised upper bound. -/
theorem twoSignalDeficit (k N BF : ℝ) (hk : 0 < k) (hN : k^2 < N)
    (hBF0 : 0 < BF) (hBF1 : BF ≤ 1) :
    0 < 1 - (1 - 1/k^2 + BF/N) ∧
    1 - (1 - 1/k^2 + BF/N) < 1/k^2 := by
  have hksq : 0 < k^2 := by positivity
  have hNp : 0 < N := lt_trans hksq hN
  have hb : BF/N ≤ 1/N := div_le_div_of_nonneg_right hBF1 hNp.le
  have hc : 1/N < 1/k^2 := by
    exact one_div_lt_one_div_of_lt hksq hN
  have hd : 0 < BF/N := div_pos hBF0 hNp
  constructor <;> linarith

#print axioms spectralBound
#print axioms alignedPeak
#print axioms coincidentNoCancellation
#print axioms addAligned
#print axioms twoSignalFormula
#print axioms twoSignalDeficit
end
end PeakDotReview
