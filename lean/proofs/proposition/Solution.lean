import Target
import Polyabolo.Growth
import Polyabolo.FirstClauses
import Polyabolo.Count

theorem wishpool_solution : wishpool_target_prop := by
  intro k
  refine ⟨Polyabolo.shapes_iff k, fun _ hs _ _ => Polyabolo.anchor_criterion_for_shapes k hs,
    ?_, Polyabolo.odd_count k⟩
  intro s hs t _
  have fitsShape := (Finset.mem_filter.mp hs).2
  have size := ((Polyabolo.shapes_iff k s).mp hs).1
  have ne : (region s).1.Nonempty := Finset.card_pos.mp (by rw [fitsShape.1, size]; omega)
  exact Polyabolo.codes_criterion ne
