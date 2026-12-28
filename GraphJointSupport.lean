import GraphSpectralHeat
import SpectralGraphBound
import Mathlib.Tactic

/-! Group equal eigenvalues before imposing arithmetic support. This avoids
the unjustified assumption that each individual eigenvector coefficient is
nonzero or that inactive eigenvalues have integral spacing. -/
open scoped BigOperators
open Matrix
namespace PeakDotReview
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def graphSpectralValues : Finset ℝ := Finset.univ.image (graphEigenvalue G)

def graphSpectralCoeff (u v : V) (r : ℝ) :=
  ∑ i ∈ Finset.univ.filter (fun i => graphEigenvalue G i=r), graphQ G v i*graphQ G u i

def graphJointSupport (u v : V) : Finset ℝ :=
  (graphSpectralValues G).filter (fun r => graphSpectralCoeff G u v r≠0)

theorem graphSpectralCoeffZero (hconn : G.Connected) (u v : V) :
    (Fintype.card V:ℝ)*graphSpectralCoeff G u v 0 = 1 := by
  simpa [graphSpectralCoeff] using graphZeroEigenProjection G hconn v u

theorem graphZeroInSupport (hconn : G.Connected) (u v : V) :
    0 ∈ graphJointSupport G u v := by
  have hnorm := graphSpectralCoeffZero G hconn u v
  have hnz : graphSpectralCoeff G u v 0 ≠ 0 := by
    intro h
    rw [h,mul_zero] at hnorm
    norm_num at hnorm
  apply Finset.mem_filter.mpr
  refine ⟨?_, hnz⟩
  by_contra h
  have hempty : Finset.univ.filter (fun i => graphEigenvalue G i=0) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    apply h
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  apply hnz
  simp [graphSpectralCoeff,hempty]

theorem graphSpectralGrouping (u v : V) (f : ℝ→ℝ) :
    (∑ r ∈ graphJointSupport G u v, graphSpectralCoeff G u v r*f r) =
    ∑ i : V, graphQ G v i*graphQ G u i*f (graphEigenvalue G i) := by
  unfold graphJointSupport
  rw [Finset.sum_filter]
  have heq (r : ℝ) : (if graphSpectralCoeff G u v r≠0 then graphSpectralCoeff G u v r*f r else 0) =
      graphSpectralCoeff G u v r*f r := by
    by_cases h : graphSpectralCoeff G u v r=0 <;> simp_all
  simp_rw [heq,graphSpectralCoeff,Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := graphSpectralValues G)
    (g := graphEigenvalue G) (fun i hi => Finset.mem_image_of_mem _ hi)
    (fun i => graphQ G v i*graphQ G u i*f (graphEigenvalue G i))]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem graphGroupedMass (u v : V) :
    ∑ r ∈ graphJointSupport G u v, |graphSpectralCoeff G u v r| ≤ 1 := by
  calc
    _ ≤ ∑ r ∈ graphSpectralValues G, |graphSpectralCoeff G u v r| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ r ∈ graphSpectralValues G, ∑ i ∈ Finset.univ.filter (fun i => graphEigenvalue G i=r), |graphQ G v i*graphQ G u i| := by
      apply Finset.sum_le_sum
      intro r hr
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : V, |graphQ G v i*graphQ G u i| :=
      Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi) _
    _ ≤ 1 := graphSpectralMass G v u

def graphIntegerSupport (u v : V) (γ : ℝ) : Prop :=
  ∀ r ∈ graphJointSupport G u v, ∃ j : ℕ, r=γ*(j:ℝ)

def graphIndex (γ r : ℝ) : ℕ := ⌊r/γ⌋₊

def graphIndexSet (u v : V) (γ : ℝ) : Finset ℕ :=
  (graphJointSupport G u v).image (graphIndex γ)

def graphNormalizedCoeff (u v : V) (γ : ℝ) (j : ℕ) :=
  (Fintype.card V:ℝ)*graphSpectralCoeff G u v (γ*(j:ℝ))

theorem graphIndexCorrect (u v : V) (γ : ℝ) (hγ : 0<γ)
    (hS : graphIntegerSupport G u v γ) {r : ℝ} (hr : r ∈ graphJointSupport G u v) :
    γ*(graphIndex γ r:ℝ)=r := by
  obtain ⟨j,rfl⟩ := hS r hr
  unfold graphIndex
  rw [show γ*(j:ℝ)/γ=(j:ℝ) from by field_simp, Nat.floor_natCast]

theorem graphIndexInj (u v : V) (γ : ℝ) (hγ : 0<γ)
    (hS : graphIntegerSupport G u v γ) :
    Set.InjOn (graphIndex γ) ↑(graphJointSupport G u v) := by
  intro r hr s hs h
  rw [← graphIndexCorrect G u v γ hγ hS hr, ← graphIndexCorrect G u v γ hγ hS hs, h]

theorem graphIndexZero (hconn : G.Connected) (u v : V) (γ : ℝ) :
    0 ∈ graphIndexSet G u v γ := by
  apply Finset.mem_image.mpr
  exact ⟨0,graphZeroInSupport G hconn u v, by simp [graphIndex]⟩

theorem graphNormalizedZero (hconn : G.Connected) (u v : V) (γ : ℝ) :
    graphNormalizedCoeff G u v γ 0 = 1 := by
  simpa [graphNormalizedCoeff] using graphSpectralCoeffZero G hconn u v

theorem graphNormalizedMass (u v : V) (γ : ℝ) (hγ : 0<γ)
    (hS : graphIntegerSupport G u v γ) :
    ∑ j ∈ graphIndexSet G u v γ, |graphNormalizedCoeff G u v γ j| ≤ (Fintype.card V:ℝ) := by
  unfold graphIndexSet
  rw [Finset.sum_image (fun r hr s hs h => graphIndexInj G u v γ hγ hS hr hs h)]
  simp only [graphNormalizedCoeff,abs_mul,abs_of_nonneg (show 0 ≤ (Fintype.card V:ℝ) from by positivity)]
  rw [← Finset.mul_sum]
  have h := graphGroupedMass G u v
  have h' : ∑ r ∈ graphJointSupport G u v, |graphSpectralCoeff G u v (γ*((graphIndex γ r):ℝ))| =
      ∑ r ∈ graphJointSupport G u v, |graphSpectralCoeff G u v r| := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [graphIndexCorrect G u v γ hγ hS hr]
  rw [h']
  simpa using mul_le_mul_of_nonneg_left h (show 0≤(Fintype.card V:ℝ) from by positivity)

theorem graphNormalizedGrouping (u v : V) (γ : ℝ) (hγ : 0<γ)
    (hS : graphIntegerSupport G u v γ) (f : ℝ→ℝ) :
    ∑ j ∈ graphIndexSet G u v γ, graphNormalizedCoeff G u v γ j*f (γ*(j:ℝ)) =
      (Fintype.card V:ℝ)*(∑ i : V, graphQ G v i*graphQ G u i*f (graphEigenvalue G i)) := by
  unfold graphIndexSet
  rw [Finset.sum_image (fun r hr s hs h => graphIndexInj G u v γ hγ hS hr hs h),
      ← graphSpectralGrouping G u v f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  unfold graphNormalizedCoeff
  rw [graphIndexCorrect G u v γ hγ hS hr]
  ring

#print axioms graphSpectralCoeffZero
#print axioms graphZeroInSupport
#print axioms graphSpectralGrouping
#print axioms graphGroupedMass
#print axioms graphIndexCorrect
#print axioms graphIndexInj
#print axioms graphIndexZero
#print axioms graphNormalizedZero
#print axioms graphNormalizedMass
#print axioms graphNormalizedGrouping
end
end PeakDotReview
