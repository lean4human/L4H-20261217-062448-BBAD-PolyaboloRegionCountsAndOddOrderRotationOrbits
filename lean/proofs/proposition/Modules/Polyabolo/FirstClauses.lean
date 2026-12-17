import Polyabolo.Growth
import Polyabolo.Translation

namespace Polyabolo

theorem anchor_criterion_for_shapes (k : ℕ) {s t : Tiling}
    (hs : s ∈ shapes k) :
    anchor (region s) = anchor (region t) ↔
      ∃ p, (atSite p (region s).1, atSite p (region s).2) = region t := by
  have size := (shapes_iff k s).mp hs |>.1
  have nonempty : s.Nonempty := Finset.card_pos.mp (by omega)
  have witness : (region s).1.Nonempty :=
    nonempty.image east
  exact anchor_eq_iff_translation witness


end Polyabolo
