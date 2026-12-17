import Target
import Mathlib.Tactic

namespace Polyabolo

def halfTurnMark (p : Site) (q : Site × Bool) : Site × Bool :=
  ((-q.1.1 - p.1, -q.1.2 - p.2), !q.2)

theorem halfTurnMark_involution (p : Site) : Function.Involutive (halfTurnMark p) := by
  rintro ⟨⟨x, y⟩, bit⟩
  cases bit <;> simp [halfTurnMark]

theorem even_marks_of_halfTurn (s : Marks) (p : Site)
    (preserved : s.image (halfTurnMark p) = s) : s.card % 2 = 0 := by
  let f := halfTurnMark p
  have symmetry : ∀ q ∈ s, f q ∈ s := by
    intro q hq
    rw [← preserved]
    exact Finset.mem_image_of_mem f hq
  have opposite : (s.filter fun q => q.2 = true).image f = s.filter fun q => q.2 ≠ true := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, ne_eq]
    constructor
    · rintro ⟨a, ⟨ha, hbit⟩, rfl⟩
      exact ⟨symmetry a ha, by simp [f, halfTurnMark, hbit]⟩
    · rintro ⟨hq, hbit⟩
      refine ⟨f q, ⟨symmetry q hq, ?_⟩, halfTurnMark_involution p q⟩
      cases ht : q.2
      · simp [f, halfTurnMark, ht]
      · contradiction
  have equal : (s.filter fun q => q.2 = true).card = (s.filter fun q => q.2 ≠ true).card := by
    rw [← opposite, Finset.card_image_of_injective _ (halfTurnMark_involution p).injective]
  have partition : (s.filter fun q => q.2 = true).card +
      (s.filter fun q => q.2 ≠ true).card = s.card := by
    classical
    simpa only [ne_eq] using Finset.card_filter_add_card_filter_not (s := s) (fun q => q.2 = true)
  rw [equal] at partition
  omega

theorem halfTurnMark_eq_turned (s : Outline) (p : Site) :
    atSite p (rotate (rotate s)).1 = s.1.image (halfTurnMark p) := by
  simp [atSite, rotate, turn, Finset.image_image, Function.comp_def]
  rfl

theorem odd_region_not_halfTurn {s : Tiling} (nonoverlap : fits s)
    (odd : s.card % 2 = 1) (p : Site) :
    (atSite p (rotate (rotate (region s))).1, atSite p (rotate (rotate (region s))).2) ≠ region s := by
  intro fixed
  have sameEast := congrArg Prod.fst fixed
  have sameMarks : (region s).1.image (halfTurnMark p) = (region s).1 := by
    simpa only [halfTurnMark_eq_turned] using sameEast
  have even := even_marks_of_halfTurn (region s).1 p sameMarks
  rw [nonoverlap.1, odd] at even
  contradiction


end Polyabolo
