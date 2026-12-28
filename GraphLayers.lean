import GraphTransport
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-! Distance layers and a normalized positive reciprocal-square ramp. -/
open scoped BigOperators
namespace PeakDotReview
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def truncLayer (u : V) (d : ℕ) (x : V) : ℕ := min (G.dist u x) d

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem truncLayerBound (u : V) (d : ℕ) (x : V) : truncLayer G u d x ≤ d := min_le_right _ _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem truncLayerEndpoints (u v : V) :
    truncLayer G u (G.dist u v) u = 0 ∧ truncLayer G u (G.dist u v) v = G.dist u v := by
  simp [truncLayer]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem truncLayerAdj (u : V) (d : ℕ) {x y : V} (ha : G.Adj x y) :
    truncLayer G u d x ≤ truncLayer G u d y + 1 ∧
    truncLayer G u d y ≤ truncLayer G u d x + 1 := by
  have h := ha.diff_dist_adj (u := u)
  unfold truncLayer
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- A connected layered graph cannot skip a layer on a path from its
    left endpoint to its right endpoint. -/
theorem layerNonempty (ℓ : V → ℕ) (u v : V) (d i : ℕ) (hi : i ≤ d)
    (hc : G.Connected) (hu : ℓ u = 0) (hv : ℓ v = d)
    (hstep : ∀ x y, G.Adj x y → ℓ y ≤ ℓ x + 1) : ∃ x, ℓ x = i := by
  classical
  by_contra! h
  have hstart : ℓ u < i := by have hnu := h u; omega
  have hprop : ∀ {a b : V}, Relation.ReflTransGen G.Adj a b → ℓ a < i → ℓ b < i := by
    intro a b hw
    induction hw with
    | refl => exact id
    | @tail b c _ ha ih =>
      intro hz
      have hb := ih hz
      have hle := hstep _ _ ha
      have hne := h c
      omega
  have hreach : Relation.ReflTransGen G.Adj u v := by
    rw [← G.reachable_eq_reflTransGen]
    exact hc u v
  have hbad := hprop hreach hstart
  omega

/-- Mass of one layer, with all vertices counted once and a zero outside it. -/
def layerMass (ℓ : V → ℕ) (s : V → ℝ) (i : ℕ) : ℝ :=
  ∑ x : V, if ℓ x = i then s x else 0

omit [DecidableEq V] in
theorem layerMassNonnegative (ℓ : V → ℕ) (s : V → ℝ) (hs : ∀ x, 0 ≤ s x) (i : ℕ) :
    0 ≤ layerMass ℓ s i := by
  unfold layerMass
  apply Finset.sum_nonneg
  intro x hx
  split_ifs <;> simp [hs]

omit [DecidableEq V] in
theorem layerMassPositive (ℓ : V → ℕ) (s : V → ℝ) (hs : ∀ x, 0 < s x)
    (i : ℕ) (hi : ∃ x, ℓ x = i) : 0 < layerMass ℓ s i := by
  classical
  obtain ⟨x,hx⟩ := hi
  unfold layerMass
  apply Finset.sum_pos'
  · intro y hy
    split_ifs <;> simp [(hs y).le]
  · exact ⟨x,Finset.mem_univ x,by simp [hx,hs]⟩

omit [DecidableEq V] in
theorem layerMassTotal (ℓ : V → ℕ) (s : V → ℝ) (d : ℕ) (hℓ : ∀ x, ℓ x ≤ d) :
    ∑ i ∈ Finset.range (d+1), layerMass ℓ s i = ∑ x : V, s x := by
  classical
  unfold layerMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have hmem : ℓ x ∈ Finset.range (d+1) := Finset.mem_range.mpr (by have h := hℓ x; omega)
  simp [hmem,eq_comm]

/-- The ramp potential decreases by precisely one specified increment
    between consecutive layers. -/
def layerRamp (ℓ : V → ℕ) (w : ℕ → ℝ) (x : V) : ℝ :=
  1 - ∑ j ∈ Finset.range (ℓ x), w j

omit [Fintype V] [DecidableEq V] in
theorem layerRampSame (ℓ : V → ℕ) (w : ℕ → ℝ) {x y : V} (h : ℓ x = ℓ y) :
    layerRamp ℓ w x - layerRamp ℓ w y = 0 := by simp [layerRamp,h]

omit [Fintype V] [DecidableEq V] in
theorem layerRampNext (ℓ : V → ℕ) (w : ℕ → ℝ) {x y : V} (h : ℓ y = ℓ x+1) :
    layerRamp ℓ w x - layerRamp ℓ w y = w (ℓ x) := by
  unfold layerRamp
  rw [h,Finset.sum_range_succ]
  ring

omit [Fintype V] [DecidableEq V] in
theorem layerRampEndpoints (ℓ : V → ℕ) (w : ℕ → ℝ) (u v : V) (d : ℕ)
    (hu : ℓ u = 0) (hv : ℓ v = d) (hsum : ∑ i ∈ Finset.range d, w i = 1) :
    layerRamp ℓ w u = 1 ∧ layerRamp ℓ w v = 0 := by
  simp [layerRamp, hu, hv, hsum]

#print axioms truncLayerBound
#print axioms truncLayerEndpoints
#print axioms truncLayerAdj
#print axioms layerNonempty
#print axioms layerMassNonnegative
#print axioms layerMassPositive
#print axioms layerMassTotal
#print axioms layerRampSame
#print axioms layerRampNext
#print axioms layerRampEndpoints
end
end PeakDotReview
