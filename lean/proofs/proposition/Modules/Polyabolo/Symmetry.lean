import Polyabolo.Translation

namespace Polyabolo

def sites (m : Marks) : Finset Site := m.image Prod.fst

def reflectSite (p : Site) : Site := (-p.1, p.2)

def sameSites (s : Outline) : Prop := sites s.1 = sites s.2

theorem region_same_sites (s : Tiling) : sameSites (region s) := by
  simp [sameSites, sites, region, east, north, Finset.image_image, Function.comp_def]

theorem translate_then_rotate (s : Outline) (p : Site) :
    rotate (translate p s) = translate (turn p) (rotate s) := by
  rcases p with ⟨px, py⟩
  have marks (m : Marks) (b : Bool → Bool) :
      (atSite (px, py) m).image (fun q => (turn q.1, b q.2)) =
        atSite (turn (px, py)) (m.image (fun q => (turn q.1, b q.2))) := by
    unfold atSite
    rw [Finset.image_image, Finset.image_image]
    apply congrArg (fun f : Site × Bool → Site × Bool => m.image f)
    funext q
    rcases q with ⟨⟨x,y⟩,color⟩
    simp [Function.comp_def, turn]
    omega
  exact Prod.ext (marks s.2 (!·)) (marks s.1 id)

theorem translate_then_reflect (s : Outline) (p : Site) :
    reflect (translate p s) = translate (reflectSite p) (reflect s) := by
  rcases p with ⟨px, py⟩
  have marks (m : Marks) (b : Bool → Bool) :
      (atSite (px, py) m).image (fun q => (reflectSite q.1, b q.2)) =
        atSite (reflectSite (px, py)) (m.image (fun q => (reflectSite q.1, b q.2))) := by
    unfold atSite
    rw [Finset.image_image, Finset.image_image]
    apply congrArg (fun f : Site × Bool → Site × Bool => m.image f)
    funext q
    rcases q with ⟨⟨x,y⟩,color⟩
    simp [Function.comp_def, reflectSite]
    omega
  exact Prod.ext (marks s.1 (!·)) (marks s.2 id)

private theorem rotate_sites (s : Outline) :
    sites (rotate s).1 = (sites s.2).image turn ∧ sites (rotate s).2 = (sites s.1).image turn := by
  simp [sites, rotate, Finset.image_image, Function.comp_def]

private theorem reflect_sites (s : Outline) :
    sites (reflect s).1 = (sites s.1).image reflectSite ∧
      sites (reflect s).2 = (sites s.2).image reflectSite := by
  simp [sites, reflect, reflectSite, Finset.image_image, Function.comp_def]

theorem rotate_same_sites {s : Outline} (h : sameSites s) : sameSites (rotate s) := by
  unfold sameSites at *
  rw [(rotate_sites s).1, (rotate_sites s).2, h]

theorem reflect_same_sites {s : Outline} (h : sameSites s) : sameSites (reflect s) := by
  unfold sameSites at *
  rw [(reflect_sites s).1, (reflect_sites s).2, h]

theorem anchor_rotate {s : Outline} (h : sameSites s) :
    anchor (rotate s) = R (anchor s) := by
  change (sites (rotate s).1).image (fun p => translate p (rotate s)) =
    ((sites s.1).image (fun p => translate p s)).image rotate
  unfold sameSites at h
  rw [(rotate_sites s).1, ← h, Finset.image_image, Finset.image_image]
  exact congrArg (fun f : Site → Outline => (sites s.1).image f)
    (funext fun p => (translate_then_rotate s p).symm)

theorem anchor_reflect (s : Outline) :
    anchor (reflect s) = (anchor s).image reflect := by
  change (sites (reflect s).1).image (fun p => translate p (reflect s)) =
    ((sites s.1).image (fun p => translate p s)).image reflect
  rw [(reflect_sites s).1, Finset.image_image, Finset.image_image]
  exact congrArg (fun f : Site → Outline => (sites s.1).image f)
    (funext fun p => (translate_then_reflect s p).symm)


end Polyabolo
