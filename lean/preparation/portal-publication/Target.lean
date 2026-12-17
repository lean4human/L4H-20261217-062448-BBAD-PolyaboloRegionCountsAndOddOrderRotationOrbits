import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card

abbrev Site := ℤ × ℤ
abbrev Tile := Site × Bool × Bool
abbrev Tiling := Finset Tile
abbrev Marks := Finset (Site × Bool)
abbrev Outline := Marks × Marks
instance markEq : DecidableEq Marks := inferInstance
instance outlineEq : DecidableEq Outline := inferInstance
abbrev Fixed := Finset Outline
instance fixedEq : DecidableEq Fixed := inferInstance

def delta (u : Bool) : ℤ := if u then 1 else -1

def near (t : Tile) : Tiling :=
  let ((x,y),a,b) := t
  {((x,y),!a,!b), ((x+delta a,y),!a,true), ((x+delta a,y),!a,false),
    ((x,y+delta b),true,!b), ((x,y+delta b),false,!b)}

def seeds : Tiling :=
  {((0,0),false,false),((0,0),false,true),((0,0),true,false),((0,0),true,true)}

def linked (r : Tile) (s : Tiling) : Prop :=
  r ∈ s ∧ ∀ u : Tiling, r ∈ u → (∃ z ∈ s, z ∉ u) →
    ∃ x ∈ s, x ∈ u ∧ ∃ y ∈ s, y ∉ u ∧ y ∈ near x

def east (p : Tile) := (p.1,p.2.1)
def north (p : Tile) := (p.1,p.2.2)
def region (s : Tiling) : Outline := (s.image east,s.image north)
def fits (s : Tiling) : Prop :=
  (region s).1.card = s.card ∧ (region s).2.card = s.card

instance (s : Tiling) : Decidable (fits s) := by unfold fits; infer_instance

def step (s : Tiling) : Finset Tiling :=
  ((s.biUnion near).filter fun t => t ∉ s).image (fun t => insert t s)

def grow : ℕ → Finset Tiling
  | 0 => seeds.image fun r => {r}
  | k+1 => (grow k).biUnion step

def shapes (k : ℕ) := (grow k).filter fits
def atSite (p : Site) (s : Marks) : Marks :=
  s.image fun q => ((q.1.1-p.1,q.1.2-p.2),q.2)
def anchor (s : Outline) : Fixed :=
  (s.1.image Prod.fst).image fun p => (atSite p s.1,atSite p s.2)

def turn (p : Site) : Site := (-p.2,p.1)
def rotate (s : Outline) : Outline :=
  (s.2.image fun p => (turn p.1,!p.2),s.1.image fun p => (turn p.1,p.2))

def reflect (s : Outline) : Outline :=
  (s.1.image fun p => ((-p.1.1,p.1.2),!p.2),s.2.image fun p => ((-p.1.1,p.1.2),p.2))

def R (c : Fixed) := c.image rotate
def orbit (c : Fixed) : Finset Fixed := {c,R c,R (R c),R (R (R c))}
def one (s : Tiling) := orbit (anchor (region s))
def free (s : Tiling) := one s ∪ orbit (anchor (reflect (region s)))
def totals (k : ℕ) :=
  (((shapes k).image (fun s => anchor (region s))).card,
    ((shapes k).image one).card,((shapes k).image free).card)

def congruentByTurn (u v : Outline) : Prop :=
  ∃ w ∈ ({u,rotate u,rotate (rotate u),rotate (rotate (rotate u))} : Finset Outline),
    ∃ p, (atSite p w.1,atSite p w.2) = v

def wishpool_target_prop : Prop :=
  ∀ k : ℕ,
    (∀ s : Tiling, s ∈ shapes k ↔ s.card = k+1 ∧ (∃ r ∈ seeds, linked r s) ∧
      Set.InjOn east ↑s ∧ Set.InjOn north ↑s) ∧
    (∀ s ∈ shapes k, ∀ t ∈ shapes k, anchor (region s) = anchor (region t) ↔
      ∃ p, (atSite p (region s).1,atSite p (region s).2) = region t) ∧
    (∀ s ∈ shapes k, ∀ t ∈ shapes k,
      (one s = one t ↔ congruentByTurn (region s) (region t)) ∧
      (free s = free t ↔ congruentByTurn (region s) (region t) ∨
        congruentByTurn (reflect (region s)) (region t))) ∧
    ((k+1) % 2 = 1 → (totals k).1 = 4 * (totals k).2.1)