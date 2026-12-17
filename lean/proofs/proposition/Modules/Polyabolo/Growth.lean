import Target
import Mathlib.Tactic

namespace Polyabolo

private theorem grow_step {k : ℕ} {u : Tiling} (hu : u ∈ grow k)
    {x y : Tile} (hx : x ∈ u) (hy : y ∉ u) (edge : y ∈ near x) :
    insert y u ∈ grow (k+1) := by
  apply Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
  exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hx,edge⟩,hy⟩,rfl⟩

private theorem linked_insert {r x y : Tile} {u : Tiling} (h : linked r u)
    (hx : x ∈ u) (edge : y ∈ near x) : linked r (insert y u) := by
  refine ⟨Finset.mem_insert_of_mem h.1, ?_⟩
  intro v root missing
  by_cases oldMissing : ∃ z ∈ u, z ∉ v
  · obtain ⟨a,ha,haV,c,hc,hcV,ac⟩ := h.2 v root oldMissing
    exact ⟨a,Finset.mem_insert_of_mem ha,haV,c,Finset.mem_insert_of_mem hc,hcV,ac⟩
  · obtain ⟨z,hz,hzV⟩ := missing
    have contains : u ⊆ v := by
      intro q hq
      by_contra no
      exact oldMissing ⟨q,hq,no⟩
    have zy : z = y := (Finset.mem_insert.mp hz).resolve_right (fun old => hzV (contains old))
    subst z
    exact ⟨x,Finset.mem_insert_of_mem hx,contains hx,y,Finset.mem_insert_self _ _,hzV,edge⟩

theorem grow_iff {k : ℕ} {s : Tiling} :
    s ∈ grow k ↔ s.card = k+1 ∧ ∃ r ∈ seeds, linked r s := by
  constructor
  · induction k generalizing s with
    | zero =>
      intro h
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      refine ⟨by simp, r, hr, by simp, ?_⟩
      intro u root missing
      obtain ⟨z,hz,hzu⟩ := missing
      simp only [Finset.mem_singleton] at hz
      exact (hzu (hz.symm ▸ root)).elim
    | succ k ih =>
      intro h
      obtain ⟨u,hu,added⟩ := Finset.mem_biUnion.mp h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp added
      obtain ⟨candidate,fresh⟩ := Finset.mem_filter.mp hy
      obtain ⟨x,hx,edge⟩ := Finset.mem_biUnion.mp candidate
      obtain ⟨size,r,seed,connected⟩ := ih hu
      exact ⟨by rw [Finset.card_insert_of_notMem fresh, size],r,seed,linked_insert connected hx edge⟩
  · rintro ⟨size,r,seed,connected⟩
    have build (j : ℕ) (small : j ≤ k) :
        ∃ u : Tiling, u ∈ grow j ∧ r ∈ u ∧ u ⊆ s ∧ u.card = j+1 := by
      induction j with
      | zero =>
        exact ⟨{r}, Finset.mem_image.mpr ⟨r,seed,rfl⟩,by simp,
          Finset.singleton_subset_iff.mpr connected.1, by simp⟩
      | succ j ih =>
        obtain ⟨u,hu,root,inside,cardU⟩ := ih (by omega)
        have missing : ∃ z ∈ s, z ∉ u := by
          by_contra no
          have back : s ⊆ u := by
            intro z hz
            by_contra absent
            exact no ⟨z,hz,absent⟩
          have cards := Finset.card_le_card back
          omega
        obtain ⟨x,_,hx,y,hy,absent,edge⟩ := connected.2 u root missing
        exact ⟨insert y u,grow_step hu hx absent edge,Finset.mem_insert_of_mem root,
          Finset.insert_subset hy inside,by rw [Finset.card_insert_of_notMem absent, cardU]⟩
    obtain ⟨u,hu,_,inside,cardU⟩ := build k le_rfl
    have same := Finset.eq_of_subset_of_card_le inside (size.trans cardU.symm).le
    exact same ▸ hu

theorem shapes_iff (k : ℕ) (s : Tiling) :
    s ∈ shapes k ↔ s.card = k+1 ∧ (∃ r ∈ seeds, linked r s) ∧
      Set.InjOn east ↑s ∧ Set.InjOn north ↑s := by
  simp only [shapes, Finset.mem_filter, grow_iff, fits, region, Finset.card_image_iff]
  tauto


end Polyabolo
