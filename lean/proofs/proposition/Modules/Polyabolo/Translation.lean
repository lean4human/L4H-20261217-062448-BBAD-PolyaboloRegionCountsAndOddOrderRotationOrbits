import Target
import Mathlib.Tactic

namespace Polyabolo

def translate (p : Site) (s : Outline) : Outline :=
  (atSite p s.1, atSite p s.2)

private def addSites (p q : Site) : Site :=
  (p.1 + q.1, p.2 + q.2)

private def negSite (p : Site) : Site :=
  (-p.1, -p.2)

theorem translation_zero (s : Outline) : translate (0, 0) s = s := by
  simp [translate, atSite]

theorem translations_compose (p q : Site) (s : Outline) :
    translate p (translate q s) = translate (addSites p q) s := by
  have marks (m : Marks) : atSite p (atSite q m) = atSite (addSites p q) m := by
    unfold atSite
    rw [Finset.image_image]
    apply congrArg (fun f : Site × Bool → Site × Bool => m.image f)
    funext t
    rcases p with ⟨px, py⟩
    rcases q with ⟨qx, qy⟩
    rcases t with ⟨⟨x, y⟩, bit⟩
    simp [addSites]
    constructor <;> omega
  exact Prod.ext (marks s.1) (marks s.2)

theorem anchor_translation (s : Outline) (p : Site) : anchor (translate p s) = anchor s := by
  ext shape
  constructor
  · intro hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨translatedMark, translatedMember, origin⟩ := Finset.mem_image.mp hq
    obtain ⟨mark, hmark, htranslated⟩ := Finset.mem_image.mp translatedMember
    have hqEq : q = (mark.1.1 - p.1, mark.1.2 - p.2) :=
      origin.symm.trans (congrArg Prod.fst htranslated).symm
    have sum : addSites q p = mark.1 := by
      rw [hqEq]
      simp [addSites]
    refine Finset.mem_image.mpr ⟨mark.1, Finset.mem_image_of_mem _ hmark, ?_⟩
    change translate mark.1 s = translate q (translate p s)
    rw [translations_compose, sum]
  · intro hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨mark, hmark, rfl⟩ := Finset.mem_image.mp hq
    let shifted : Site := (mark.1.1 - p.1, mark.1.2 - p.2)
    have added : addSites shifted p = mark.1 := by simp [shifted, addSites]
    have markAtShift : (shifted, mark.2) ∈ (translate p s).1 := Finset.mem_image_of_mem _ hmark
    refine Finset.mem_image.mpr ⟨shifted, Finset.mem_image_of_mem Prod.fst markAtShift, ?_⟩
    change translate shifted (translate p s) = translate mark.1 s
    rw [translations_compose, added]

theorem anchor_eq_iff_translation {s t : Outline} (nonempty : s.1.Nonempty) :
    anchor s = anchor t ↔ ∃ p, translate p s = t := by
  constructor
  · intro h
    obtain ⟨point, hp⟩ := nonempty
    have code : translate point.1 s ∈ anchor t := by
      rw [← h]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp)
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp code
    change translate q t = translate point.1 s at hq
    refine ⟨addSites (negSite q) point.1, ?_⟩
    rw [← translations_compose, ← hq, translations_compose]
    have sum : addSites (negSite q) q = (0, 0) := by simp [addSites, negSite]
    rw [sum, translation_zero]
  · rintro ⟨p, rfl⟩
    exact (anchor_translation s p).symm


end Polyabolo
