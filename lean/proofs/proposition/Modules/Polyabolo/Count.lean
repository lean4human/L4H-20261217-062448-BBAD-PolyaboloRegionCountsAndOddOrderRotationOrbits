import Polyabolo.RotatedTilings
import Polyabolo.FirstClauses
import Polyabolo.HalfTurn
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Polyabolo

private theorem orbit_card_four (c : Fixed) (half : R (R c) ≠ c) :
    (orbit c).card = 4 := by
  have first : R c ≠ c := by
    intro h
    apply half
    rw [h, h]
  have third : R (R (R c)) ≠ c := by
    intro h
    apply first
    have h' := congrArg R h
    rw [code_rotate_four] at h'
    exact h'.symm
  have next : R (R c) ≠ R c := fun h => first (rotate_code_injective h)
  have last : R (R (R c)) ≠ R (R c) := fun h => next (rotate_code_injective h)
  have middle : R (R (R c)) ≠ R c := fun h => half (rotate_code_injective h)
  unfold orbit
  rw [Finset.card_insert_of_notMem (by simp [first.symm, half.symm, third.symm]),
    Finset.card_insert_of_notMem (by simp [next.symm, middle.symm]),
    Finset.card_insert_of_notMem (by simp [last.symm]), Finset.card_singleton]

private theorem half_ne_of_odd {k : ℕ} {s : Tiling} (hs : s ∈ shapes k)
    (odd : (k+1) % 2 = 1) : R (R (anchor (region s))) ≠ anchor (region s) := by
  intro fixed
  have fit : fits s := (Finset.mem_filter.mp hs).2
  have size := ((shapes_iff k s).mp hs).1
  have ne : (region s).1.Nonempty := Finset.card_pos.mp (by rw [fit.1, size]; omega)
  have same := region_same_sites s
  have one := anchor_rotate same
  have two := anchor_rotate (rotate_same_sites same)
  rw [one, fixed] at two
  have someShift := (anchor_eq_iff_translation
    (rotate_ne_empty_east (rotate_same_sites same) (rotate_ne_empty_east same ne))).mp two
  obtain ⟨p, shift⟩ := someShift
  exact odd_region_not_halfTurn fit (size ▸ odd) p shift

def translationCodes (k : ℕ) : Finset Fixed := (shapes k).image (fun s => anchor (region s))

private theorem rotation_closed {k : ℕ} {c : Fixed} (hc : c ∈ translationCodes k) :
    R c ∈ translationCodes k := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
  refine Finset.mem_image.mpr ⟨s.image rotateTile, rotate_preserves_shapes hs, ?_⟩
  rw [region_rotateTile, anchor_rotate (region_same_sites s)]

private theorem orbit_inside {k : ℕ} {c : Fixed} (hc : c ∈ translationCodes k) :
    orbit c ⊆ translationCodes k := by
  intro d hd
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact hc
  · exact rotation_closed hc
  · exact rotation_closed (rotation_closed hc)
  · exact rotation_closed (rotation_closed (rotation_closed hc))

theorem odd_count (k : ℕ) (odd : (k+1) % 2 = 1) :
    (totals k).1 = 4 * (totals k).2.1 := by
  let codes := translationCodes k
  let classes := codes.image orbit
  have count : ∑ group ∈ classes, (codes.filter fun c => orbit c = group).card = codes.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    ext d
    exact Finset.mem_filter.trans ⟨And.left, fun h => ⟨h, Finset.mem_image_of_mem orbit h⟩⟩
  have part (group : Finset Fixed) (hg : group ∈ classes) :
      (codes.filter fun c => orbit c = group).card = 4 := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hg
    have equal : (codes.filter fun d => orbit d = orbit c) = orbit c := by
      ext d
      rw [Finset.mem_filter]
      exact ⟨fun ⟨_, eq⟩ => (orbit_eq_iff_mem c d).mp eq.symm,
        fun h => ⟨orbit_inside hc h, orbit_eq_of_mem h⟩⟩
    rw [equal]
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
    exact orbit_card_four _ (half_ne_of_odd hs odd)
  rw [Finset.sum_congr rfl part] at count
  change codes.card = 4 * ((shapes k).image one).card
  have projection : classes = (shapes k).image one := by
    rw [show classes = ((shapes k).image (fun s => anchor (region s))).image orbit from rfl,
      Finset.image_image]
    rfl
  simpa [projection, Nat.mul_comm] using count.symm

end Polyabolo
