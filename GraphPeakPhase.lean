import GraphLatticeAsymptotic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-! Phase alignment for exact peak transfer. The positive-time +i convention
is the conjugate of the usual −i convention (coefficients are real).
This establishes lattice spacing π/t, not yet integral spacing 1. -/
open scoped BigOperators
open Matrix
namespace PeakDotReview
noncomputable section

theorem pairNormEquality {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι→ℂ)
    (a b : ι) (ha : a∈s) (hb : b∈s) (hab : a≠b)
    (h : ‖∑ i ∈ s,z i‖ = ∑ i ∈ s, ‖z i‖) :
    ‖z a+z b‖=‖z a‖+‖z b‖ := by
  have hb' : b∈s.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  have H1 := Finset.sum_erase_add s z ha
  have H2 := Finset.sum_erase_add (s.erase a) z hb'
  have N1 := Finset.sum_erase_add s (fun i=>‖z i‖) ha
  have N2 := Finset.sum_erase_add (s.erase a) (fun i=>‖z i‖) hb'
  rw [← H1,← H2,add_assoc,add_comm (z b) (z a),← N1,← N2] at h
  have hu := norm_add_le (∑ i ∈ (s.erase a).erase b,z i) (z a+z b)
  have hr := norm_sum_le ((s.erase a).erase b) z
  have hab' := norm_add_le (z a) (z b)
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def graphPeakTerm (u v : V) (t r : ℝ) : ℂ :=
    (graphSpectralCoeff G u v r:ℂ)*Complex.exp (((t*r:ℝ):ℂ)*Complex.I)

def graphExactPeak (u v : V) (t : ℝ) : Prop :=
    ‖∑ r ∈ graphJointSupport G u v, graphPeakTerm G u v t r‖ =
      ∑ r ∈ graphJointSupport G u v, |graphSpectralCoeff G u v r|

theorem graphPeakTermNorm (u v : V) (t r : ℝ) :
    ‖graphPeakTerm G u v t r‖ = |graphSpectralCoeff G u v r| := by
  rw [graphPeakTerm,norm_mul,Complex.norm_exp_ofReal_mul_I, mul_one,Complex.norm_real]
  rfl

theorem graphCoeffZeroPositive (hconn : G.Connected) (u v : V) :
    0<graphSpectralCoeff G u v 0 := by
  have h := graphSpectralCoeffZero G hconn u v
  have hn : 0≤(Fintype.card V:ℝ) := by positivity
  by_contra! hneg
  have hh := mul_nonpos_of_nonneg_of_nonpos hn hneg
  linarith

theorem graphPeakTermZero (u v : V) (t : ℝ) :
    graphPeakTerm G u v t 0 = (graphSpectralCoeff G u v 0:ℂ) := by simp [graphPeakTerm]

theorem graphPeakSineZero (hconn : G.Connected) (u v : V) (t : ℝ)
    (hpeak : graphExactPeak G u v t) {r : ℝ} (hr : r∈graphJointSupport G u v) :
    Real.sin (t*r)=0 := by
  by_cases hzero : r=0
  · simp [hzero]
  have h0 := graphZeroInSupport G hconn u v
  have hpos := graphCoeffZeroPositive G hconn u v
  have hnorm : ‖∑ i ∈ graphJointSupport G u v, graphPeakTerm G u v t i‖ =
      ∑ i ∈ graphJointSupport G u v, ‖graphPeakTerm G u v t i‖ := by
    simpa only [graphExactPeak,graphPeakTermNorm] using hpeak
  have hpair := pairNormEquality (graphJointSupport G u v) (graphPeakTerm G u v t) r 0 hr h0 hzero hnorm
  have hcol := norm_add_eq_iff_real.mp hpair
  have him := congrArg Complex.im hcol
  rw [graphPeakTermZero G u v t] at him
  simp only [Complex.smul_im, smul_eq_mul, Complex.ofReal_im,mul_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos] at him
  have hterm := (mul_eq_zero.mp him).resolve_left hpos.ne'
  have hc : graphSpectralCoeff G u v r≠0 := (Finset.mem_filter.mp hr).2
  unfold graphPeakTerm at hterm
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.exp_ofReal_mul_I_im] at hterm
  exact (mul_eq_zero.mp hterm).resolve_left hc

theorem graphJointNonnegative (u v : V) {r : ℝ} (hr : r∈graphJointSupport G u v) : 0≤r := by
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).1
  exact he ▸ graphEigenNonnegative G i

theorem graphPeakLattice (hconn : G.Connected) (u v : V) (t : ℝ) (ht : 0<t)
    (hpeak : graphExactPeak G u v t) :
    graphIntegerSupport G u v (Real.pi/t) := by
  intro r hr
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp (graphPeakSineZero G hconn u v t hpeak hr)
  have hr0 := graphJointNonnegative G u v hr
  have hkn : 0≤(k:ℝ) := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h Real.pi_pos
    have := mul_nonneg ht.le hr0
    linarith
  have hkz : 0≤k := by exact_mod_cast hkn
  refine ⟨k.toNat,?_⟩
  rw [show (k.toNat:ℝ)=(k:ℝ) from by exact_mod_cast Int.toNat_of_nonneg hkz]
  field_simp [ht.ne']
  linarith

/-- Finite vertex lower bound directly from exact peak at time t. This does
not use the rationality/integrality of joint support. -/
theorem graphExactPeakTimedBound (hconn : G.Connected) (u v : V)
    (hd : 4≤G.dist u v) (t : ℝ) (ht : 0<t) (hpeak : graphExactPeak G u v t) :
    (Real.pi/t)*(G.dist u v:ℝ)^3 /
      (28*Real.exp 2*(1+2*Real.log (⌈3*Real.log (Fintype.card V:ℝ)⌉₊:ℝ))) ≤ (Fintype.card V:ℝ) :=
  graphLatticeSizeBound G hconn u v hd (Real.pi/t) (div_pos Real.pi_pos ht)
    (graphPeakLattice G hconn u v t ht hpeak)

#print axioms pairNormEquality
#print axioms graphPeakTermNorm
#print axioms graphCoeffZeroPositive
#print axioms graphPeakTermZero
#print axioms graphPeakSineZero
#print axioms graphJointNonnegative
#print axioms graphPeakLattice
#print axioms graphExactPeakTimedBound
end
end PeakDotReview
