import Polyabolo.Symmetry
import Mathlib.Tactic

namespace Polyabolo

def mirrorCode (c : Fixed) : Fixed := c.image reflect

theorem rotate_four (s : Outline) : rotate (rotate (rotate (rotate s))) = s := by
  rcases s with ⟨a,b⟩
  simp [rotate, turn, Finset.image_image, Function.comp_def]

theorem reflect_twice (s : Outline) : reflect (reflect s) = s := by
  rcases s with ⟨a,b⟩
  simp [reflect, Finset.image_image, Function.comp_def]

theorem reflect_rotate (s : Outline) :
    reflect (rotate s) = rotate (rotate (rotate (reflect s))) := by
  rcases s with ⟨a,b⟩
  simp [rotate, turn, reflect, Finset.image_image, Function.comp_def]

theorem code_rotate_four (c : Fixed) : R (R (R (R c))) = c := by
  ext x
  simp [R, Finset.image_image, Function.comp_def, rotate_four]

theorem code_reflect_twice (c : Fixed) : mirrorCode (mirrorCode c) = c := by
  ext x
  simp [mirrorCode, Finset.image_image, Function.comp_def, reflect_twice]

theorem code_reflect_rotate (c : Fixed) : mirrorCode (R c) = R (R (R (mirrorCode c))) := by
  simp only [R, mirrorCode, Finset.image_image, Function.comp_def, reflect_rotate]

theorem rotate_code_injective : Function.Injective R := by
  intro c d h
  have success := congrArg (fun x => R (R (R x))) h
  simpa only [code_rotate_four] using success

theorem orbit_rotate (c : Fixed) : orbit (R c) = orbit c := by
  ext d
  simp [orbit, code_rotate_four, or_left_comm, or_comm]

theorem orbit_eq_of_mem {c d : Fixed} (h : d ∈ orbit c) : orbit d = orbit c := by
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp only [orbit_rotate]

theorem orbit_eq_iff_mem (c d : Fixed) : orbit c = orbit d ↔ d ∈ orbit c := by
  constructor
  · intro h
    rw [h]
    simp [orbit]
  · intro h
    exact (orbit_eq_of_mem h).symm

def bothOrbits (c : Fixed) : Finset Fixed := orbit c ∪ orbit (mirrorCode c)

theorem bothOrbits_reflect (c : Fixed) : bothOrbits (mirrorCode c) = bothOrbits c := by
  simp only [bothOrbits, code_reflect_twice, Finset.union_comm]

theorem bothOrbits_rotate (c : Fixed) : bothOrbits (R c) = bothOrbits c := by
  simp only [bothOrbits, code_reflect_rotate, orbit_rotate]

theorem bothOrbits_eq_of_mem {c d : Fixed} (h : d ∈ bothOrbits c) : bothOrbits d = bothOrbits c := by
  simp only [bothOrbits, Finset.mem_union, orbit, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
    simp only [bothOrbits_rotate, bothOrbits_reflect]

theorem bothOrbits_eq_iff_mem (c d : Fixed) : bothOrbits c = bothOrbits d ↔ d ∈ bothOrbits c := by
  constructor
  · intro h
    rw [h]
    simp [bothOrbits, orbit]
  · intro h
    exact (bothOrbits_eq_of_mem h).symm

theorem rotate_ne_empty_east {s : Outline} (same : sameSites s) (ne : s.1.Nonempty) :
    (rotate s).1.Nonempty := by
  have west : (sites s.2).Nonempty := by
    rw [← same]
    exact ne.image Prod.fst
  have east : s.2.Nonempty := Finset.image_nonempty.mp west
  exact east.image _

theorem reflect_ne_empty_east {s : Outline} (ne : s.1.Nonempty) : (reflect s).1.Nonempty :=
  ne.image _

theorem turn_orbit_iff_congruent {s t : Outline} (same : sameSites s) (ne : s.1.Nonempty) :
    anchor t ∈ orbit (anchor s) ↔ congruentByTurn s t := by
  have same1 := rotate_same_sites same
  have same2 := rotate_same_sites same1
  have ne1 := rotate_ne_empty_east same ne
  have ne2 := rotate_ne_empty_east same1 ne1
  have ne3 := rotate_ne_empty_east same2 ne2
  have sq := anchor_rotate same1
  have cube := anchor_rotate same2
  rw [anchor_rotate same] at sq
  rw [sq] at cube
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton]
  rw [← cube, ← sq, ← anchor_rotate same]
  unfold congruentByTurn
  simp only [Finset.mem_insert, Finset.mem_singleton, or_and_right, exists_or, exists_eq_left]
  simp only [eq_comm (a := anchor t), anchor_eq_iff_translation ne, anchor_eq_iff_translation ne1,
    anchor_eq_iff_translation ne2, anchor_eq_iff_translation ne3, translate]

theorem codes_criterion {s t : Tiling} (ne : (region s).1.Nonempty) :
    (one s = one t ↔ congruentByTurn (region s) (region t)) ∧
      (free s = free t ↔ congruentByTurn (region s) (region t) ∨
        congruentByTurn (reflect (region s)) (region t)) := by
  have same := region_same_sites s
  refine ⟨(orbit_eq_iff_mem _ _).trans (turn_orbit_iff_congruent same ne), ?_⟩
  have free_is_both (u : Tiling) : free u = bothOrbits (anchor (region u)) := by
    unfold free bothOrbits one mirrorCode
    rw [anchor_reflect]
  rw [free_is_both, free_is_both, bothOrbits_eq_iff_mem]
  simp only [bothOrbits, Finset.mem_union, mirrorCode, ← anchor_reflect, turn_orbit_iff_congruent same ne,
    turn_orbit_iff_congruent (reflect_same_sites same) (reflect_ne_empty_east ne)]


end Polyabolo
