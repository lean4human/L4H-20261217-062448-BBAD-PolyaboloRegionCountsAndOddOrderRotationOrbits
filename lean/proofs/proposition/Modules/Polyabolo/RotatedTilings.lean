import Polyabolo.Growth
import Polyabolo.Orbits

namespace Polyabolo

def rotateTile (t : Tile) : Tile := (turn t.1, !t.2.2, t.2.1)

theorem rotateTile_four (t : Tile) :
    rotateTile (rotateTile (rotateTile (rotateTile t))) = t := by
  rcases t with ⟨⟨x,y⟩,a,b⟩
  simp [rotateTile, turn]

theorem rotateTile_injective : Function.Injective rotateTile := by
  intro x y eq
  simpa only [rotateTile_four] using
    congrArg (fun t => rotateTile (rotateTile (rotateTile t))) eq

theorem rotateTile_near (t : Tile) : (near t).image rotateTile = near (rotateTile t) := by
  rcases t with ⟨⟨x,y⟩,a,b⟩
  cases a <;> cases b <;> ext q <;>
    simp [near, rotateTile, turn, delta, Finset.image_insert, or_assoc, or_comm, add_comm]

theorem rotateTile_seed (t : Tile) (h : t ∈ seeds) : rotateTile t ∈ seeds := by
  simp only [seeds, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

theorem region_rotateTile (u : Tiling) : region (u.image rotateTile) = rotate (region u) := by
  simp [region, rotate, east, north, rotateTile, Finset.image_image, Function.comp_def]

theorem rotate_preserves_fits {s : Tiling} (hs : fits s) : fits (s.image rotateTile) := by
  have first : Function.Injective (fun q : Site × Bool => (turn q.1, !q.2)) := by
    rintro ⟨⟨x,y⟩,a⟩ ⟨⟨u,v⟩,b⟩ eq
    simpa [turn, and_comm] using eq
  have second : Function.Injective (fun q : Site × Bool => (turn q.1, q.2)) := by
    rintro ⟨⟨x,y⟩,a⟩ ⟨⟨u,v⟩,b⟩ eq
    simpa [turn, and_comm] using eq
  unfold fits at *
  rw [region_rotateTile, Finset.card_image_of_injective _ rotateTile_injective]
  change ((region s).2.image _).card = s.card ∧ ((region s).1.image _).card = s.card
  rw [Finset.card_image_of_injective _ first, Finset.card_image_of_injective _ second]
  exact ⟨hs.2, hs.1⟩

theorem rotate_preserves_growth {k : ℕ} {s : Tiling} (hs : s ∈ grow k) :
    s.image rotateTile ∈ grow k := by
  induction k generalizing s with
  | zero =>
    change s ∈ seeds.image (fun t : Tile => ({t} : Tiling)) at hs
    have singleton (t : Tile) : ({t} : Tiling).image rotateTile = {rotateTile t} :=
      Finset.image_singleton rotateTile t
    obtain ⟨t, seed, rfl⟩ := Finset.mem_image.mp hs
    have h : ({rotateTile t} : Tiling) ∈ grow 0 :=
      Finset.mem_image.mpr ⟨rotateTile t, rotateTile_seed t seed, rfl⟩
    exact singleton t ▸ h
  | succ k ih =>
    obtain ⟨u, hu, added⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp added
    obtain ⟨candidate, fresh⟩ := Finset.mem_filter.mp hy
    obtain ⟨x, hx, edge⟩ := Finset.mem_biUnion.mp candidate
    refine Finset.mem_biUnion.mpr ⟨u.image rotateTile, ih hu, ?_⟩
    refine Finset.mem_image.mpr ⟨rotateTile y, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨rotateTile x, Finset.mem_image_of_mem _ hx, ?_⟩
      rw [← rotateTile_near]
      exact Finset.mem_image_of_mem _ edge
    · rintro h
      obtain ⟨t, mem, eq⟩ := Finset.mem_image.mp h
      exact fresh ((rotateTile_injective eq) ▸ mem)
    · exact (Finset.image_insert rotateTile y u).symm

theorem rotate_preserves_shapes {k : ℕ} {s : Tiling} (hs : s ∈ shapes k) :
    s.image rotateTile ∈ shapes k := by
  obtain ⟨grown, good⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨rotate_preserves_growth grown, rotate_preserves_fits good⟩


end Polyabolo
