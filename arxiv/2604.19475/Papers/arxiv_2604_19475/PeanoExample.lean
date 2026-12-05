module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateo Sanabria, Carlos Varela, Camilo
   Rocha, Nicolas Cardozo, "Equational and Inductive Reasoning for Maude in Athena",
   arXiv:2604.19475, https://arxiv.org/abs/2604.19475. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19475.EquationalProvability
public import Papers.arxiv_2604_19475.CastInjectivity

/-!
# Running Example `PEANO` and Equational Non-Vacuity Witnesses (`lst:Peano_maude`)

This module formalizes the order-sorted `PEANO` Maude specification (`main.tex`, Listings
`lst:Peano_maude` and `lst:peano_athena`) with subsorts `Even < Nat`, `NzNat < Nat`, constructors
`zero : → Even` and `s : Nat → NzNat`, defined addition `plus : Nat × Nat → Nat`, and conditional
membership `s(s(N)) : Even if N : Even`.

We prove all standing Maude functional-module hypotheses (`peanoSig_strictlySensible`,
`peanoSort_hasKindTop`, `peanoTheory_sortDecreasing`, `peanoTheory_terminating`, open
`peanoTheory_confluent`, `peanoTheory_groundConfluent`, and `peanoTheory_sufficientlyComplete`),
verify `tr_S(s) = domain` for all three sorts (`peanoTheory_trSort_domain`), construct the
standard `ℕ`-model (`peanoNatModel`), and exhibit the unconditional non-degenerate joint
non-vacuity witness `peano_witness_equationalProvability` exercising `equationalProvability_ground`,
`equationalProvability_open_confluent`, `initialAlgebra_kind_equiv`, and
`equationalProvability_with_castInj`.
-/

namespace Papers.arxiv_2604_19475

public section

/-! ### Part 1: The `PEANO` order-sorted functional module (`lst:Peano_maude`) -/

/-- Sorts of the `PEANO` specification (`Even < Nat`, `NzNat < Nat`). -/
public inductive PeanoSort : Type where
  | even
  | nzNat
  | nat
  deriving DecidableEq

/-- Subsort relation on `PeanoSort`: reflexive closure of `even < nat` and `nzNat < nat`. -/
@[expose]
public def PeanoSort.le : PeanoSort → PeanoSort → Prop
  | _, .nat => True
  | .even, .even => True
  | .nzNat, .nzNat => True
  | _, _ => False

/-- `PartialOrder` instance on `PeanoSort`. -/
public instance instPartialOrderPeanoSort : PartialOrder PeanoSort where
  le := PeanoSort.le
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [PeanoSort.le]
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [PeanoSort.le]

/-- Every sort of `PeanoSort` lies below the top sort `nat`. -/
public theorem peanoSort_le_nat (s : PeanoSort) : s ≤ .nat := by
  cases s <;> trivial

/-- All sorts in `PeanoSort` lie in the same connected component as `nat`. -/
public theorem peanoSort_sameKind_nat (s : PeanoSort) : SameKind s .nat :=
  sameKind_of_le (peanoSort_le_nat s)

/-- `PeanoSort` has a unique top sort (`nat`) in its single connected component. -/
public theorem peanoSort_hasKindTop : HasKindTop PeanoSort := fun s ↦
  ⟨.nat, peanoSort_sameKind_nat s, fun t _ ↦ peanoSort_le_nat t⟩

/-- `kindTop` on `PeanoSort` is constantly `nat`. -/
public theorem peanoSort_kindTop (s : PeanoSort) : kindTop peanoSort_hasKindTop s = .nat :=
  le_antisymm (peanoSort_le_nat _)
    (le_kindTop_of_sameKind peanoSort_hasKindTop (peanoSort_sameKind_nat s))

/-- Operator names of the `PEANO` specification. -/
public inductive PeanoOp : Type where
  | zero
  | s
  | plus
  deriving DecidableEq

/-- Constructor declaration `zero : → Even`. -/
public abbrev peanoDeclZero : OpDecl PeanoSort PeanoOp := ⟨.zero, [], .even⟩

/-- Constructor declaration `s : Nat → NzNat`. -/
public abbrev peanoDeclS : OpDecl PeanoSort PeanoOp := ⟨.s, [.nat], .nzNat⟩

/-- Domain sort list of `s : Nat → NzNat`. -/
public theorem peanoDeclS_dom : peanoDeclS.dom = [.nat] := by rfl

/-- Defined operator declaration `plus : Nat × Nat → Nat`. -/
public abbrev peanoDeclPlus : OpDecl PeanoSort PeanoOp := ⟨.plus, [.nat, .nat], .nat⟩

/-- Domain sort list of `plus : Nat × Nat → Nat`. -/
public theorem peanoDeclPlus_dom : peanoDeclPlus.dom = [.nat, .nat] := by rfl

/-- Codomain sort of `plus : Nat × Nat → Nat`. -/
public theorem peanoDeclPlus_cod : peanoDeclPlus.cod = .nat := by rfl

/-- Full signature `Σ` of `PEANO`. -/
public abbrev peanoSig : OSSignature PeanoSort PeanoOp where
  ops := { d | d = peanoDeclZero ∨ d = peanoDeclS ∨ d = peanoDeclPlus }

/-- Constructor subsignature `Ω` of `PEANO` (`zero`, `s`). -/
public abbrev peanoCtors : OSSignature PeanoSort PeanoOp where
  ops := { d | d = peanoDeclZero ∨ d = peanoDeclS }

/-- Equation `plus(zero, n) = n` (`n : Nat`, indexed by `true : Bool`). -/
public abbrev peanoEqZero : OSEquation PeanoSort PeanoOp Bool peanoSig where
  varSort _ := .nat
  lhs := .app .plus [.app .zero [], .var true]
  rhs := .var true
  lhsSort := .nat
  rhsSort := .nat
  lhs_hasSort := RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
    (.cons (RawTerm.HasSort.app (d := peanoDeclZero) (Or.inl rfl) .nil (peanoSort_le_nat .even))
      (.cons (.var (le_refl _)) .nil)) (le_refl _)
  rhs_hasSort := .var (le_refl _)
  sameKind := sameKind_refl PeanoSort.nat

/-- Equation `plus(s(m), n) = s(plus(m, n))` (`m = false`, `n = true : Nat`). -/
public abbrev peanoEqSucc : OSEquation PeanoSort PeanoOp Bool peanoSig where
  varSort _ := .nat
  lhs := .app .plus [.app .s [.var false], .var true]
  rhs := .app .s [.app .plus [.var false, .var true]]
  lhsSort := .nat
  rhsSort := .nzNat
  lhs_hasSort := RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
    (.cons (RawTerm.HasSort.app (d := peanoDeclS) (Or.inr (Or.inl rfl))
        (.cons (.var (le_refl _)) .nil) (peanoSort_le_nat .nzNat))
      (.cons (.var (le_refl _)) .nil)) (le_refl _)
  rhs_hasSort := RawTerm.HasSort.app (d := peanoDeclS) (Or.inr (Or.inl rfl))
    (.cons (RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
        (.cons (.var (le_refl _)) (.cons (.var (le_refl _)) .nil)) (le_refl _)) .nil) (le_refl _)
  sameKind := sameKind_symm (peanoSort_sameKind_nat .nzNat)

/-- Conditional membership `s(s(n)) : Even if n : Even` (`main.tex`, Listing `lst:Peano_maude`). -/
public abbrev peanoCmbEven : OSMembership PeanoSort PeanoOp Bool peanoSig where
  varSort _ := .nat
  term := .app .s [.app .s [.var false]]
  termSort := .nzNat
  term_hasSort := RawTerm.HasSort.app (d := peanoDeclS) (Or.inr (Or.inl rfl))
    (.cons (RawTerm.HasSort.app (d := peanoDeclS) (Or.inr (Or.inl rfl))
      (.cons (.var (le_refl _)) .nil) (peanoSort_le_nat .nzNat)) .nil) (le_refl _)
  targetSort := .even
  sameKind := sameKind_trans (peanoSort_sameKind_nat .nzNat)
    (sameKind_symm (peanoSort_sameKind_nat .even))
  conds := [.mem (.var false) .nat .even (.var (le_refl _))
    (sameKind_symm (peanoSort_sameKind_nat .even))]

/-- Complete order-sorted Maude functional module `PEANO`. -/
public abbrev peanoTheory : OSTheory PeanoSort PeanoOp Bool where
  sig := peanoSig
  ctors := peanoCtors
  ctors_sub := fun _ h ↦ by rcases h with rfl | rfl <;> simp
  attrs := ∅
  eqs := { e | e = peanoEqZero ∨ e = peanoEqSucc }
  memberships := { m | m = peanoCmbEven }

private theorem peanoList_le_refl : ∀ l : List PeanoSort, List.Forall₂ (· ≤ ·) l l
  | [] => .nil
  | _ :: l => .cons (le_refl _) (peanoList_le_refl l)

private theorem peanoForall₂_append {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {m₁ m₂ : List β},
      List.Forall₂ R l₁ m₁ → List.Forall₂ R l₂ m₂ → List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂)
  | [], _, [], _, .nil, h₂ => h₂
  | _ :: _, _, _ :: _, _, .cons ha h₁, h₂ => .cons ha (peanoForall₂_append h₁ h₂)

/-- `peanoSig` is strictly sensible (each operator name has a unique declaration). -/
public theorem peanoSig_strictlySensible : peanoSig.StrictlySensible := by
  refine ⟨?_, ?_⟩
  · intro d₁ h₁ d₂ h₂ hc
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      first | rfl | exact absurd hc.1 (by decide)
  · intro d hd
    refine ⟨d, hd, argCompatible_refl d, fun d' hd' hc ↦ ?_⟩
    rcases hd with rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl <;>
      first | exact peanoList_le_refl _ | exact absurd hc.1 (by decide)

/-- Every declaration in `peanoSig` is maximal in its argument-compatibility class. -/
public theorem peano_isMaxRep {d : OpDecl PeanoSort PeanoOp} (hd : d ∈ peanoSig.ops) :
    peanoSig.IsMaxRep d := by
  refine ⟨hd, fun d' hd' hc ↦ ?_⟩
  rcases hd with rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl <;>
    first | exact peanoList_le_refl _ | exact absurd hc.1 (by decide)

/-- The maximal representative of any declaration in `peanoSig` is itself. -/
public theorem peano_maxRep_eq {d : OpDecl PeanoSort PeanoOp} (hd : d ∈ peanoSig.ops) :
    peanoSig.maxRep peanoSig_strictlySensible hd = d :=
  peanoSig.maxRep_of_isMaxRep peanoSig_strictlySensible (peano_isMaxRep hd)

/-- Every sort of `PEANO` participates in `Even < Nat` or `NzNat < Nat`, so `tr_S` maps all three
sorts to Athena `domain`s (`main.tex:1049-1050`). -/
public theorem peanoTheory_trSort_domain (s : PeanoSort) :
    trSort peanoTheory peanoSig_strictlySensible s = .domain := by
  apply trSort_eq_domain
  intro ⟨hIso, _⟩
  cases s with
  | even =>
    have hlt : PeanoSort.even < .nat :=
      lt_iff_le_not_ge.mpr ⟨by trivial, by simp [LE.le, PeanoSort.le]⟩
    exact hlt.ne (hIso .nat (Or.inr hlt.le)).symm
  | nzNat =>
    have hlt : PeanoSort.nzNat < .nat :=
      lt_iff_le_not_ge.mpr ⟨by trivial, by simp [LE.le, PeanoSort.le]⟩
    exact hlt.ne (hIso .nat (Or.inr hlt.le)).symm
  | nat =>
    have hlt : PeanoSort.even < .nat :=
      lt_iff_le_not_ge.mpr ⟨by trivial, by simp [LE.le, PeanoSort.le]⟩
    exact hlt.ne (hIso .even (Or.inl hlt.le))

/-- `peanoTheory` is sort-decreasing. -/
public theorem peanoTheory_sortDecreasing : peanoTheory.IsSortDecreasing := by
  intro eq heq s hs
  rcases heq with rfl | rfl
  · generalize hEq : peanoEqZero.lhs = t at hs
    cases hs with
    | var => cases hEq
    | @app d hd _ _ _ hcod =>
      injection hEq with hname _
      rcases hd with rfl | rfl | rfl
      · exact PeanoOp.noConfusion hname
      · exact PeanoOp.noConfusion hname
      · exact .var hcod
  · generalize hEq : peanoEqSucc.lhs = t at hs
    cases hs with
    | var => cases hEq
    | @app d hd _ _ _ hcod =>
      injection hEq with hname _
      rcases hd with rfl | rfl | rfl
      · exact PeanoOp.noConfusion hname
      · exact PeanoOp.noConfusion hname
      · exact peanoEqSucc.rhs_hasSort.mono (le_trans (peanoSort_le_nat .nzNat) hcod)

private def peanoWeight {W : Type*} : RawTerm PeanoOp W → ℕ
  | .var _ => 1
  | .app .zero _ => 1
  | .app .s [a] => peanoWeight a + 1
  | .app .plus [a, b] => 2 * peanoWeight a + peanoWeight b + 1
  | .app _ _ => 1

private theorem peanoWeight_step {W : Type*} {varSort : W → PeanoSort}
    {t u : RawTerm PeanoOp W} (h : RewriteStepE peanoTheory varSort t u) :
    peanoWeight u < peanoWeight t := by
  induction h with
  | root heq θ _ =>
    rcases heq with rfl | rfl
    · simp only [RawTerm.subst_app_apply, RawTerm.subst_var_apply, List.map, peanoWeight]
      omega
    · simp only [RawTerm.subst_app_apply, RawTerm.subst_var_apply, List.map, peanoWeight]
      omega
  | @cong d hd pre post a a' hargs _ _ ih =>
    have hlen := forall₂_length_eq hargs
    rcases hd with rfl | rfl | rfl
    · simp at hlen
    · cases pre with
      | nil =>
        cases post with
        | nil => simp only [List.nil_append, peanoWeight]; omega
        | cons _ _ => simp at hlen
      | cons _ _ => simp at hlen
    · cases pre with
      | nil =>
        cases post with
        | nil => simp at hlen
        | cons b post' =>
          cases post' with
          | nil => simp only [List.nil_append, peanoWeight]; omega
          | cons _ _ => simp at hlen
      | cons x rest =>
        cases rest with
        | nil =>
          cases post with
          | nil => simp only [List.cons_append, List.nil_append, peanoWeight]; omega
          | cons _ _ => simp at hlen
        | cons _ _ => simp at hlen

/-- `peanoTheory` is operationally terminating (strictly decreases `peanoWeight`). -/
public theorem peanoTheory_terminating : peanoTheory.IsOperationallyTerminating := fun _ ↦
  Subrelation.wf (fun h ↦ peanoWeight_step h) (InvImage.wf peanoWeight Nat.lt_wfRel.wf)

private def peanoPlusNF {W : Type*} :
    RawTerm PeanoOp W → RawTerm PeanoOp W → RawTerm PeanoOp W
  | .app .zero [], y => y
  | .app .s [x], y => .app .s [peanoPlusNF x y]
  | x, y => .app .plus [x, y]

private def peanoNF {W : Type*} : RawTerm PeanoOp W → RawTerm PeanoOp W
  | .var v => .var v
  | .app .zero [] => .app .zero []
  | .app .s [a] => .app .s [peanoNF a]
  | .app .plus [a, b] => peanoPlusNF (peanoNF a) (peanoNF b)
  | t => t

private theorem peanoPlusNF_hasSort {W : Type*} {varSort : W → PeanoSort}
    {x y : RawTerm PeanoOp W} (hx : x.HasSort peanoSig varSort .nat)
    (hy : y.HasSort peanoSig varSort .nat) :
    (peanoPlusNF x y).HasSort peanoSig varSort .nat := by
  induction x using RawTerm.ind with
  | hvar v =>
    exact RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
      (.cons hx (.cons hy .nil)) (le_refl _)
  | happ op args ih =>
    cases op with
    | zero =>
      cases args with
      | nil => exact hy
      | cons _ _ =>
        exact RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
          (.cons hx (.cons hy .nil)) (le_refl _)
    | s =>
      cases args with
      | nil =>
        exact RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
          (.cons hx (.cons hy .nil)) (le_refl _)
      | cons a rest =>
        cases rest with
        | nil =>
          have ha : a.HasSort peanoSig varSort .nat := by
            generalize hEq : RawTerm.app PeanoOp.s [a] = u at hx
            cases hx with
            | var => cases hEq
            | @app d hd _ hargs _ _ =>
              injection hEq with hname hargsEq; subst hargsEq
              rcases hd with rfl | rfl | rfl
              · exact PeanoOp.noConfusion hname
              · cases hargs with | cons h1 _ => exact h1
              · exact PeanoOp.noConfusion hname
          exact RawTerm.HasSort.app (d := peanoDeclS) (Or.inr (Or.inl rfl))
            (.cons (ih a (by simp) ha) .nil) (peanoSort_le_nat .nzNat)
        | cons _ _ =>
          exact RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
            (.cons hx (.cons hy .nil)) (le_refl _)
    | plus =>
      exact RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
        (.cons hx (.cons hy .nil)) (le_refl _)

private theorem peano_rewStar_s {W : Type*} {varSort : W → PeanoSort}
    {x y : RawTerm PeanoOp W} (h : RewriteModAStar peanoTheory varSort .nat x y) :
    RewriteModAStar peanoTheory varSort .nat (.app .s [x]) (.app .s [y]) := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    refine ih.tail ?_
    rcases hbc with ⟨t₁, t₂, ha₁, hrew, ha₂⟩
    have hdS : peanoDeclS ∈ peanoSig.ops := Or.inr (Or.inl rfl)
    exact ⟨.app .s [t₁], .app .s [t₂],
      AEquiv.cong (d := peanoDeclS) hdS (peanoSort_le_nat .nzNat) (dsPre := [])
        (dsPost := []) rfl .nil .nil ha₁,
      RewriteStepE.cong (d := peanoDeclS) hdS (pre := []) (post := [])
        (.cons ha₁.hasSort.2 .nil) (.cons ha₂.hasSort.1 .nil) hrew,
      AEquiv.cong (d := peanoDeclS) hdS (peanoSort_le_nat .nzNat) (dsPre := [])
        (dsPost := []) rfl .nil .nil ha₂⟩

private theorem peano_rewStar_plus_left {W : Type*} {varSort : W → PeanoSort}
    {x₁ x₂ y : RawTerm PeanoOp W} (hy : y.HasSort peanoSig varSort .nat)
    (h : RewriteModAStar peanoTheory varSort .nat x₁ x₂) :
    RewriteModAStar peanoTheory varSort .nat (.app .plus [x₁, y]) (.app .plus [x₂, y]) := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    refine ih.tail ?_
    rcases hbc with ⟨t₁, t₂, ha₁, hrew, ha₂⟩
    have hdP : peanoDeclPlus ∈ peanoSig.ops := Or.inr (Or.inr rfl)
    exact ⟨.app .plus [t₁, y], .app .plus [t₂, y],
      AEquiv.cong (d := peanoDeclPlus) hdP (le_refl _) (dsPre := [])
        (dsPost := [.nat]) rfl .nil (.cons hy .nil) ha₁,
      RewriteStepE.cong (d := peanoDeclPlus) hdP (pre := []) (post := [y])
        (.cons ha₁.hasSort.2 (.cons hy .nil))
        (.cons ha₂.hasSort.1 (.cons hy .nil)) hrew,
      AEquiv.cong (d := peanoDeclPlus) hdP (le_refl _) (dsPre := [])
        (dsPost := [.nat]) rfl .nil (.cons hy .nil) ha₂⟩

private theorem peano_rewStar_plus_right {W : Type*} {varSort : W → PeanoSort}
    {x y₁ y₂ : RawTerm PeanoOp W} (hx : x.HasSort peanoSig varSort .nat)
    (h : RewriteModAStar peanoTheory varSort .nat y₁ y₂) :
    RewriteModAStar peanoTheory varSort .nat (.app .plus [x, y₁]) (.app .plus [x, y₂]) := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    refine ih.tail ?_
    rcases hbc with ⟨t₁, t₂, ha₁, hrew, ha₂⟩
    have hdP : peanoDeclPlus ∈ peanoSig.ops := Or.inr (Or.inr rfl)
    exact ⟨.app .plus [x, t₁], .app .plus [x, t₂],
      AEquiv.cong (d := peanoDeclPlus) hdP (le_refl _) (dsPre := [.nat])
        (dsPost := []) rfl (.cons hx .nil) .nil ha₁,
      RewriteStepE.cong (d := peanoDeclPlus) hdP (pre := [x]) (post := [])
        (.cons hx (.cons ha₁.hasSort.2 .nil))
        (.cons hx (.cons ha₂.hasSort.1 .nil)) hrew,
      AEquiv.cong (d := peanoDeclPlus) hdP (le_refl _) (dsPre := [.nat])
        (dsPost := []) rfl (.cons hx .nil) .nil ha₂⟩

private theorem peanoPlusNF_red {W : Type*} {varSort : W → PeanoSort}
    {x y : RawTerm PeanoOp W} (hx : x.HasSort peanoSig varSort .nat)
    (hy : y.HasSort peanoSig varSort .nat) :
    RewriteModAStar peanoTheory varSort .nat (.app .plus [x, y]) (peanoPlusNF x y) := by
  induction x using RawTerm.ind with
  | hvar v => exact .refl
  | happ op args ih =>
    cases op with
    | zero =>
      cases args with
      | nil =>
        refine .single ⟨.app .plus [.app .zero [], y], y,
          .refl (RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
            (.cons hx (.cons hy .nil)) (le_refl _)), ?_, .refl hy⟩
        have hθ : ∀ b : Bool, (fun _ : Bool ↦ y) b |>.HasSort peanoSig varSort
            (peanoEqZero.varSort b) := fun _ ↦ hy
        have hroot := RewriteStepE.root (T := peanoTheory) (varSort := varSort)
          (eq := peanoEqZero) (Or.inl rfl) (fun _ ↦ y) hθ
        simpa [peanoEqZero] using hroot
      | cons _ _ => exact .refl
    | s =>
      cases args with
      | nil => exact .refl
      | cons a rest =>
        cases rest with
        | nil =>
          have ha : a.HasSort peanoSig varSort .nat := by
            generalize hEq : RawTerm.app PeanoOp.s [a] = u at hx
            cases hx with
            | var => cases hEq
            | @app d hd _ hargs _ _ =>
              injection hEq with hname hargsEq; subst hargsEq
              rcases hd with rfl | rfl | rfl
              · exact PeanoOp.noConfusion hname
              · cases hargs with | cons h1 _ => exact h1
              · exact PeanoOp.noConfusion hname
          have hstep1 : RewriteStepModA peanoTheory varSort .nat
              (.app .plus [.app .s [a], y]) (.app .s [.app .plus [a, y]]) := by
            refine ⟨.app .plus [.app .s [a], y], .app .s [.app .plus [a, y]],
              .refl (RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
                (.cons hx (.cons hy .nil)) (le_refl _)), ?_,
              .refl (RawTerm.HasSort.app (d := peanoDeclS) (Or.inr (Or.inl rfl))
                (.cons (RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
                  (.cons ha (.cons hy .nil)) (le_refl _)) .nil) (peanoSort_le_nat .nzNat))⟩
            let θ : Bool → RawTerm PeanoOp W := fun b ↦ if b then y else a
            have hθ : ∀ b, (θ b).HasSort peanoSig varSort (peanoEqSucc.varSort b) := by
              intro b; cases b <;> assumption
            have hroot := RewriteStepE.root (T := peanoTheory) (varSort := varSort)
              (eq := peanoEqSucc) (Or.inr rfl) θ hθ
            simpa [peanoEqSucc, θ] using hroot
          exact Relation.ReflTransGen.head hstep1 (peano_rewStar_s (ih a (by simp) ha))
        | cons _ _ => exact .refl
    | plus => exact .refl

private theorem peanoNF_hasSort_and_red {W : Type*} {varSort : W → PeanoSort}
    {t : RawTerm PeanoOp W} {s : PeanoSort} (ht : t.HasSort peanoSig varSort s) :
    (peanoNF t).HasSort peanoSig varSort .nat ∧
      RewriteModAStar peanoTheory varSort .nat t (peanoNF t) := by
  revert s ht
  induction t using RawTerm.ind with
  | hvar v =>
    intro s ht
    exact ⟨ht.mono (peanoSort_le_nat s), .refl⟩
  | happ op args ih =>
    intro s ht
    cases ht with
    | @app d hd _ hargs _ _ =>
      rcases hd with rfl | rfl | rfl
      · cases hargs
        exact ⟨RawTerm.HasSort.app (d := peanoDeclZero) (Or.inl rfl) .nil
          (peanoSort_le_nat .even), .refl⟩
      · cases hargs with
        | cons ha hnil =>
          cases hnil
          obtain ⟨haNF, hredA⟩ := ih _ (by simp) ha
          exact ⟨RawTerm.HasSort.app (d := peanoDeclS) (Or.inr (Or.inl rfl))
            (.cons haNF .nil) (peanoSort_le_nat .nzNat), peano_rewStar_s hredA⟩
      · cases hargs with
        | cons ha hrest =>
          cases hrest with
          | cons hb hnil =>
            cases hnil
            obtain ⟨haNF, hredA⟩ := ih _ (by simp) ha
            obtain ⟨hbNF, hredB⟩ := ih _ (by simp) hb
            exact ⟨peanoPlusNF_hasSort haNF hbNF,
              (peano_rewStar_plus_left hb hredA).trans
                ((peano_rewStar_plus_right haNF hredB).trans (peanoPlusNF_red haNF hbNF))⟩

private theorem peanoNF_of_osEq {W : Type*} {varSort : W → PeanoSort}
    {t u : RawTerm PeanoOp W} (h : OSEqProvable peanoTheory varSort t u) :
    peanoNF t = peanoNF u := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @cong d hd pre post a b h₁ h₂ _ ih =>
    have hlen := forall₂_length_eq h₁
    rcases hd with rfl | rfl | rfl
    · simp at hlen
    · cases pre with
      | nil =>
        cases post with
        | nil => simp only [List.nil_append, peanoNF, ih]
        | cons _ _ => simp at hlen
      | cons _ _ => simp at hlen
    · cases pre with
      | nil =>
        cases post with
        | nil => simp at hlen
        | cons x post' =>
          cases post' with
          | nil => simp only [List.nil_append, peanoNF, ih]
          | cons _ _ => simp at hlen
      | cons x rest =>
        cases rest with
        | nil =>
          cases post with
          | nil => simp only [List.cons_append, List.nil_append, peanoNF, ih]
          | cons _ _ => simp at hlen
        | cons _ _ => simp at hlen
  | instEq heq θ _ =>
    rcases heq with rfl | rfl
    · simp only [RawTerm.subst_app_apply, RawTerm.subst_var_apply, List.map, peanoNF, peanoPlusNF]
    · simp only [RawTerm.subst_app_apply, RawTerm.subst_var_apply, List.map, peanoNF, peanoPlusNF]
  | assoc ha _ _ _ => exact False.elim ha
  | comm ha _ _ => exact False.elim ha
  | idLeft ha _ => exact False.elim ha
  | idRight ha _ => exact False.elim ha

/-- `peanoTheory` is confluent modulo `A` on ALL open terms in any variable context. -/
public theorem peanoTheory_confluent (W : Type*) (varSort : W → PeanoSort) :
    peanoTheory.IsConfluentModA peanoSort_hasKindTop W varSort := by
  intro t u s₁ s₂ ht hu hos
  rw [peanoSort_kindTop]
  obtain ⟨hNFt, hredT⟩ := peanoNF_hasSort_and_red ht
  obtain ⟨_, hredU⟩ := peanoNF_hasSort_and_red hu
  refine ⟨peanoNF t, peanoNF u, hredT, hredU, ?_⟩
  rw [peanoNF_of_osEq hos]
  exact .refl (peanoNF_of_osEq hos ▸ hNFt)

/-- `peanoTheory` is ground confluent modulo `A`. -/
public theorem peanoTheory_groundConfluent :
    peanoTheory.IsGroundConfluentModA peanoSort_hasKindTop :=
  peanoTheory_confluent Empty Empty.elim

private theorem peano_osEq_of_rewStar {W : Type*} {varSort : W → PeanoSort}
    {t u : RawTerm PeanoOp W} (ht : t.HasSort peanoSig varSort .nat)
    (h : RewriteModAStar peanoTheory varSort .nat t u) :
    OSEqProvable peanoTheory varSort t u := by
  induction h with
  | refl => exact .refl ht
  | @tail b c _ hbc ih =>
    have hAEq : ∀ {s : PeanoSort} {x y : RawTerm PeanoOp W}, AEquiv peanoTheory varSort s x y →
        OSEqProvable peanoTheory varSort x y := by
      intro s x y ha
      induction ha with
      | refl hx => exact .refl hx
      | symm _ ih' => exact .symm ih'
      | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
      | mono _ _ ih' => exact ih'
      | @cong d hd _ _ _ pre post a a' dsPre dsPost hdom hpre hpost ha' ih' =>
        have h₁ : List.Forall₂ (RawTerm.HasSort peanoSig varSort) (pre ++ a :: post) d.dom :=
          hdom.symm ▸ peanoForall₂_append hpre (.cons ha'.hasSort.1 hpost)
        have h₂ : List.Forall₂ (RawTerm.HasSort peanoSig varSort) (pre ++ a' :: post) d.dom :=
          hdom.symm ▸ peanoForall₂_append hpre (.cons ha'.hasSort.2 hpost)
        exact .cong hd h₁ h₂ ih'
      | assoc ha _ _ _ => exact False.elim ha
      | comm ha _ _ => exact False.elim ha
      | idLeft ha _ => exact False.elim ha
      | idRight ha _ => exact False.elim ha
    have hStepEq : ∀ {x y : RawTerm PeanoOp W}, RewriteStepE peanoTheory varSort x y →
        OSEqProvable peanoTheory varSort x y := by
      intro x y hstep
      induction hstep with
      | root heq θ hθ => exact .instEq heq θ hθ
      | cong hd h₁ h₂ _ ih' => exact .cong hd h₁ h₂ ih'
    rcases hbc with ⟨t₁, t₂, ha₁, hrew, ha₂⟩
    exact ih.trans ((hAEq ha₁).trans ((hStepEq hrew).trans (hAEq ha₂)))

private theorem peanoPlusNF_ctor_ground {x y : RawTerm PeanoOp Empty}
    (hx : x.HasSort peanoCtors Empty.elim .nat) (hy : y.HasSort peanoCtors Empty.elim .nat) :
    (peanoPlusNF x y).HasSort peanoCtors Empty.elim .nat := by
  induction x using RawTerm.ind with
  | hvar v => exact v.elim
  | happ op args ih =>
    cases hx with
    | @app d hd _ hargs _ _ =>
      rcases hd with rfl | rfl
      · cases hargs; exact hy
      · cases hargs with
        | cons ha hnil =>
          cases hnil
          exact RawTerm.HasSort.app (d := peanoDeclS) (Or.inr rfl)
            (.cons (ih _ (by simp) ha) .nil) (peanoSort_le_nat .nzNat)

private theorem peanoNF_ctor_ground {t : RawTerm PeanoOp Empty} {s : PeanoSort}
    (ht : t.HasSort peanoSig Empty.elim s) :
    (peanoNF t).HasSort peanoCtors Empty.elim s := by
  revert s ht
  induction t using RawTerm.ind with
  | hvar v => exact v.elim
  | happ op args ih =>
    intro s ht
    cases ht with
    | @app d hd _ hargs _ hcod =>
      rcases hd with rfl | rfl | rfl
      · cases hargs
        exact RawTerm.HasSort.app (d := peanoDeclZero) (Or.inl rfl) .nil hcod
      · cases hargs with
        | cons ha hnil =>
          cases hnil
          exact RawTerm.HasSort.app (d := peanoDeclS) (Or.inr rfl)
            (.cons (ih _ (by simp) ha) .nil) hcod
      · cases hargs with
        | cons ha hrest =>
          cases hrest with
          | cons hb hnil =>
            cases hnil
            have hsNat : s = .nat := le_antisymm (peanoSort_le_nat s) hcod
            subst hsNat
            exact peanoPlusNF_ctor_ground (ih _ (by simp) ha) (ih _ (by simp) hb)

/-- `peanoTheory` is sufficiently complete with respect to `peanoCtors = {zero, s}`. -/
public theorem peanoTheory_sufficientlyComplete : peanoTheory.IsSufficientlyComplete := by
  intro s t ht
  refine ⟨peanoNF t, peanoNF_ctor_ground ht, ?_⟩
  exact peano_osEq_of_rewStar (ht.mono (peanoSort_le_nat s)) (peanoNF_hasSort_and_red ht).2

/-! ### Standard `ℕ`-model of `tr(PEANO)` and non-degenerate joint witnesses -/

/-- Standard natural-number model of `tr(PEANO)`: every sort carries `ℕ`, `zero ↦ 0`,
`s(n) ↦ n + 1`, `plus(m, n) ↦ m + n`, casts are the identity, `is_even(n) ↔ Even n`,
`is_nzNat(n) ↔ 0 < n`, `is_nat(n) ↔ True`. -/
public noncomputable abbrev peanoNatModel :
    MSAlgebra (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) where
  carrier _ := ℕ
  evalFunc sym args :=
    match sym with
    | .op d _ =>
      match d with
      | ⟨.zero, [], .even⟩ => 0
      | ⟨.s, [.nat], .nzNat⟩ => args ⟨0, Nat.zero_lt_succ 0⟩ + 1
      | ⟨.plus, [.nat, .nat], .nat⟩ =>
        args ⟨0, Nat.zero_lt_succ 1⟩ + args ⟨1, Nat.lt_succ_self 1⟩
      | _ => 0
    | .cast _ _ _ => args ⟨0, Nat.zero_lt_succ 0⟩
  evalPred pred args :=
    match pred with
    | .isSort .even => ∃ k : ℕ, args ⟨0, Nat.zero_lt_succ 0⟩ = 2 * k
    | .isSort .nzNat => 0 < args ⟨0, Nat.zero_lt_succ 0⟩
    | .isSort .nat => True

private theorem peanoNatModel_eval_castChain {W : Type*} {varSort : W → PeanoSort}
    (ρ : ∀ x : W, peanoNatModel.carrier (varSort x)) {s₁ s₂ : PeanoSort} (hle : s₁ ≤ s₂)
    (t : MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) varSort s₁) :
    ((castChain hle t).eval peanoNatModel ρ : ℕ) = (t.eval peanoNatModel ρ : ℕ) := by
  classical
  by_cases h : s₁ = s₂
  · subst h; simp only [castChain_refl]
  · rw [castChain_of_lt (lt_of_le_of_ne hle h), castApp_eval]

private def peanoEvalRaw {W : Type*} (ρ : W → ℕ) : RawTerm PeanoOp W → ℕ
  | .var x => ρ x
  | .app .zero [] => 0
  | .app .s [a] => peanoEvalRaw ρ a + 1
  | .app .plus [a, b] => peanoEvalRaw ρ a + peanoEvalRaw ρ b
  | .app _ _ => 0

private theorem peanoNatModel_eval_trTermAt {W : Type*} {varSort : W → PeanoSort}
    (ρ : ∀ x : W, peanoNatModel.carrier (varSort x)) {t : RawTerm PeanoOp W} {s : PeanoSort}
    (ht : t.HasSort peanoSig varSort s) :
    ((trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop ht).eval
      peanoNatModel ρ : ℕ) = peanoEvalRaw ρ t := by
  revert s ht
  induction t using RawTerm.ind with
  | hvar x =>
    intro s ht
    cases ht with
    | var h =>
      rw [trTermAt_var peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop h,
        peanoNatModel_eval_castChain, MSTerm.eval_var]
      rfl
  | happ op args ih =>
    intro s ht
    cases ht with
    | @app d hd _ hargs _ hcod =>
      rw [trTermAt_app peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hd hargs hcod,
        peanoNatModel_eval_castChain]
      have hmax := peano_maxRep_eq hd
      rcases hd with rfl | rfl | rfl
      · cases hargs
        have haux : ∀ (f : OpDecl PeanoSort PeanoOp) (hf : peanoSig.IsMaxRep f)
            (hfeq : f = peanoDeclZero)
            (as : ∀ i : Fin f.dom.length,
              MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
                varSort (f.dom[i])),
            (MSTerm.app (AthenaSym.op f hf) as).eval peanoNatModel ρ = 0 := by
          intro f hf hfeq as; subst hfeq; simp only [MSTerm.eval_app, peanoNatModel]
        exact haux _ _ hmax _
      · cases hargs with
        | @cons a _ _ _ ha hnil =>
          cases hnil
          have haux : ∀ (f : OpDecl PeanoSort PeanoOp) (hf : peanoSig.IsMaxRep f)
              (hfeq : f = peanoDeclS)
              (as : ∀ i : Fin f.dom.length,
                MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
                  varSort (f.dom[i])),
              ((as ⟨0, by simp [hfeq, peanoDeclS]⟩).eval peanoNatModel ρ : ℕ) = peanoEvalRaw ρ a →
              ((MSTerm.app (AthenaSym.op f hf) as).eval peanoNatModel ρ : ℕ) =
                peanoEvalRaw ρ a + 1 := by
            intro f hf hfeq as h0; subst hfeq
            rw [MSTerm.eval_app]; exact congrArg (· + 1) h0
          refine haux _ _ hmax _ ?_
          exact ih a (by simp) _
      · cases hargs with
        | @cons a _ _ _ ha hrest =>
          cases hrest with
          | @cons b _ _ _ hb hnil =>
            cases hnil
            have haux : ∀ (f : OpDecl PeanoSort PeanoOp) (hf : peanoSig.IsMaxRep f)
                (hfeq : f = peanoDeclPlus)
                (as : ∀ i : Fin f.dom.length,
                  MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
                    varSort (f.dom[i])),
                ((as ⟨0, by simp [hfeq, peanoDeclPlus]⟩).eval peanoNatModel ρ : ℕ) =
                  peanoEvalRaw ρ a →
                ((as ⟨1, by simp [hfeq, peanoDeclPlus]⟩).eval peanoNatModel ρ : ℕ) =
                  peanoEvalRaw ρ b →
                ((MSTerm.app (AthenaSym.op f hf) as).eval peanoNatModel ρ : ℕ) =
                  peanoEvalRaw ρ a + peanoEvalRaw ρ b := by
              intro f hf hfeq as h0 h1; subst hfeq
              rw [MSTerm.eval_app]; exact congrArg₂ (· + ·) h0 h1
            exact haux _ _ hmax _ (ih a (by simp) _) (ih b (by simp) _)

/-- `peanoNatModel` satisfies all translated axioms `trAxioms peanoTheory`. -/
public theorem peanoNatModel_satisfies :
    peanoNatModel.SatisfiesTheory
      (trAxioms peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) := by
  intro ax hax
  rcases hax with ⟨eq, heq, rfl⟩ | ⟨m, hm, rfl⟩
  · refine MSEquation.realize_toOpenAxiom_of_eq _ eq fun ρ ↦ ?_
    rcases heq with (hCore | hAttr) | hFunc
    · rcases hCore with ⟨s₁, s₂, s₃, h₁₂, h₂₃, rfl⟩
      rw [castApp_eval, castApp_eval, castApp_eval]
    · rcases hAttr with ⟨_, _, _, _, _, ha, _⟩ | ⟨_, _, _, _, _, ha, _⟩ |
          ⟨_, _, _, _, _, _, _, ha, _⟩ <;> exact False.elim ha
    · rcases hFunc with ⟨oseq, hoseq, rfl⟩
      rw [liftAthenaTerm_eval, liftAthenaTerm_eval, peanoNatModel_eval_trTermAt,
        peanoNatModel_eval_trTermAt]
      rcases hoseq with rfl | rfl
      · simp only [peanoEvalRaw]; omega
      · simp only [peanoEvalRaw]; omega
  · intro ρ
    rcases hm with rfl
    dsimp only [peanoCmbEven, List.map] at ρ ⊢
    rw [MSBoundedFormula.realize_imp, MSBoundedFormula.andList_singleton, trMemCond_mem_realize]
    rintro ⟨k, hk⟩
    rw [MSBoundedFormula.realize_pred]
    dsimp only [peanoNatModel] at hk ⊢
    rw [peanoNatModel_eval_trTermAt] at hk
    rw [MSTerm.eval_liftToCtx, liftAthenaTerm_eval, peanoNatModel_eval_trTermAt]
    refine ⟨k + 1, ?_⟩
    simp only [peanoEvalRaw] at hk ⊢
    omega

/-- Instantiation of `plus(zero, u) = u` in `peanoTheory`. -/
public theorem peanoTheory_plus_zero {W : Type*} {varSort : W → PeanoSort}
    {u : RawTerm PeanoOp W} (hu : u.HasSort peanoSig varSort .nat) :
    OSEqProvable peanoTheory varSort (.app .plus [.app .zero [], u]) u := by
  simpa [peanoEqZero] using
    OSEqProvable.instEq (T := peanoTheory) (eq := peanoEqZero) (Or.inl rfl)
      (fun _ ↦ u) (fun _ ↦ hu)

/-- Instantiation of `plus(s(a), b) = s(plus(a, b))` in `peanoTheory`. -/
public theorem peanoTheory_plus_succ {W : Type*} {varSort : W → PeanoSort}
    {a b : RawTerm PeanoOp W} (ha : a.HasSort peanoSig varSort .nat)
    (hb : b.HasSort peanoSig varSort .nat) :
    OSEqProvable peanoTheory varSort
      (.app .plus [.app .s [a], b]) (.app .s [.app .plus [a, b]]) := by
  let θ : Bool → RawTerm PeanoOp W := fun x ↦ if x then b else a
  have hθ : ∀ x, (θ x).HasSort peanoSig varSort (peanoEqSucc.varSort x) := by
    intro x
    cases x with
    | false => exact ha
    | true => exact hb
  simpa [peanoEqSucc, θ] using
    OSEqProvable.instEq (T := peanoTheory) (eq := peanoEqSucc) (Or.inr rfl) θ hθ

/-- **Joint Non-Vacuity Witness 1 (Theorem `theo:correquality`, `initialAlgebra_kind_equiv`, and
`equationalProvability_with_castInj`)**: `peanoTheory` simultaneously satisfies all standing
Maude hypotheses, equates `plus(s(zero), zero)` with `s(zero)` in `ℰ`, `trEqs`, and `β⁺`, and
separates `s(zero)` from `zero` in the initial algebra quotient bijection. -/
public theorem peano_witness_equationalProvability :
    peanoTheory.sig.StrictlySensible ∧
    peanoTheory.IsSortDecreasing ∧
    peanoTheory.IsOperationallyTerminating ∧
    peanoTheory.IsGroundConfluentModA peanoSort_hasKindTop ∧
    peanoTheory.IsSufficientlyComplete ∧
    ∃ (h1 : (RawTerm.app (V := Empty) PeanoOp.plus [.app .s [.app .zero []], .app .zero []]).HasSort
        peanoSig Empty.elim .nat)
      (h2 : (RawTerm.app (V := Empty) PeanoOp.s [.app .zero []]).HasSort
        peanoSig Empty.elim .nzNat)
      (h0 : (RawTerm.app (V := Empty) PeanoOp.zero []).HasSort peanoSig Empty.elim .even),
      MSEqProvable (trEqs peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) Empty.elim
        (trTermKind peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop h1)
        ((kindTop_eq_of_sameKind peanoSort_hasKindTop
          (sameKind_symm (peanoSort_sameKind_nat .nzNat))).symm ▸
          trTermKind peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop h2) ∧
      MSFOLProvable (trAxiomsWithCastInj peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
        Empty.elim
        (.equal
          (trTermKind peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop h1).toNilCtx
          ((kindTop_eq_of_sameKind peanoSort_hasKindTop
            (sameKind_symm (peanoSort_sameKind_nat .nzNat))).symm ▸
            trTermKind peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop h2).toNilCtx) ∧
      initialAlgebra_kind_equiv peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
          peanoTheory_sortDecreasing peanoTheory_terminating peanoTheory_groundConfluent .nat
          (Quotient.mk _ ⟨.app .s [.app .zero []],
            h2.mono (le_kindTop_of_sameKind peanoSort_hasKindTop
              (sameKind_symm (peanoSort_sameKind_nat .nzNat)))⟩) ≠
        initialAlgebra_kind_equiv peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
          peanoTheory_sortDecreasing peanoTheory_terminating peanoTheory_groundConfluent .nat
          (Quotient.mk _ ⟨.app .zero [],
            h0.mono (le_kindTop_of_sameKind peanoSort_hasKindTop
              (sameKind_symm (peanoSort_sameKind_nat .even)))⟩) := by
  refine ⟨peanoSig_strictlySensible, peanoTheory_sortDecreasing, peanoTheory_terminating,
    peanoTheory_groundConfluent, peanoTheory_sufficientlyComplete, ?_⟩
  have h0 : (RawTerm.app (V := Empty) PeanoOp.zero []).HasSort peanoSig Empty.elim .even :=
    RawTerm.HasSort.app (d := peanoDeclZero) (Or.inl rfl) .nil (le_refl _)
  have h2 : (RawTerm.app (V := Empty) PeanoOp.s [.app .zero []]).HasSort
      peanoSig Empty.elim .nzNat :=
    RawTerm.HasSort.app (d := peanoDeclS) (Or.inr (Or.inl rfl))
      (.cons (h0.mono (peanoSort_le_nat .even)) .nil) (le_refl _)
  have h1 : (RawTerm.app (V := Empty) PeanoOp.plus [.app .s [.app .zero []], .app .zero []]).HasSort
      peanoSig Empty.elim .nat :=
    RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
      (.cons (h2.mono (peanoSort_le_nat .nzNat)) (.cons (h0.mono (peanoSort_le_nat .even)) .nil))
      (le_refl _)
  have hos : OSEqProvable peanoTheory Empty.elim
      (.app .plus [.app .s [.app .zero []], .app .zero []]) (.app .s [.app .zero []]) := by
    have hstep1 : OSEqProvable peanoTheory Empty.elim
        (.app .plus [.app .s [.app .zero []], .app .zero []])
        (.app .s [.app .plus [.app .zero [], .app .zero []]]) := by
      have hθ : ∀ b : Bool, (RawTerm.app (V := Empty) PeanoOp.zero []).HasSort
          peanoSig Empty.elim (peanoEqSucc.varSort b) := fun _ ↦ h0.mono (peanoSort_le_nat .even)
      simpa [peanoEqSucc] using
        OSEqProvable.instEq (T := peanoTheory) (eq := peanoEqSucc) (Or.inr rfl)
          (fun _ ↦ .app .zero []) hθ
    have hstep2 : OSEqProvable peanoTheory Empty.elim
        (.app .plus [.app .zero [], .app .zero []]) (.app .zero []) := by
      have hθ : ∀ b : Bool, (RawTerm.app (V := Empty) PeanoOp.zero []).HasSort
          peanoSig Empty.elim (peanoEqZero.varSort b) := fun _ ↦ h0.mono (peanoSort_le_nat .even)
      simpa [peanoEqZero] using
        OSEqProvable.instEq (T := peanoTheory) (eq := peanoEqZero) (Or.inl rfl)
          (fun _ ↦ .app .zero []) hθ
    exact hstep1.trans (.cong (d := peanoDeclS) (Or.inr (Or.inl rfl)) (pre := []) (post := [])
      (.cons (RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
        (.cons (h0.mono (peanoSort_le_nat .even))
          (.cons (h0.mono (peanoSort_le_nat .even)) .nil)) (le_refl _)) .nil)
      (.cons (h0.mono (peanoSort_le_nat .even)) .nil) hstep2)
  refine ⟨h1, h2, h0, ?_, ?_, ?_⟩
  · exact (equationalProvability_ground peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
      peanoTheory_sortDecreasing peanoTheory_terminating peanoTheory_groundConfluent
      h1 h2 (sameKind_symm (peanoSort_sameKind_nat .nzNat))).mp hos
  · exact (equationalProvability_with_castInj peanoTheory peanoSig_strictlySensible
      peanoSort_hasKindTop h1 h2 (sameKind_symm (peanoSort_sameKind_nat .nzNat))).1.mp hos
  · intro heq
    have hq := (initialAlgebra_kind_equiv peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
      peanoTheory_sortDecreasing peanoTheory_terminating peanoTheory_groundConfluent .nat).injective
      heq
    have hos' : OSEqProvable peanoTheory Empty.elim (.app .s [.app .zero []]) (.app .zero []) :=
      Quotient.exact hq
    have hms := (equationalProvability_ground peanoTheory peanoSig_strictlySensible
      peanoSort_hasKindTop peanoTheory_sortDecreasing peanoTheory_terminating
      peanoTheory_groundConfluent h2 h0
      (sameKind_trans (peanoSort_sameKind_nat .nzNat)
        (sameKind_symm (peanoSort_sameKind_nat .even)))).mp hos'
    have hfol := (trMemberships_conservative peanoTheory peanoSig_strictlySensible
      peanoSort_hasKindTop _ _).1.mp hms
    have hsat := MSFOLProvable.sound hfol peanoNatModel peanoNatModel_satisfies
      (fun x : Empty ↦ x.elim)
    simp only [MSBoundedFormula.realize_equal, MSTerm.eval_liftToCtx] at hsat
    have hCast : ∀ {k₁ k₂ : PeanoSort} (hk : k₁ = k₂)
        (m : MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
          Empty.elim k₁),
        ((hk ▸ m).eval peanoNatModel (fun x : Empty ↦ x.elim) : ℕ) =
          (m.eval peanoNatModel (fun x : Empty ↦ x.elim) : ℕ) := by
      intro _ _ hk _; subst hk; rfl
    rw [hCast, peanoNatModel_eval_trTermAt, peanoNatModel_eval_trTermAt] at hsat
    simp [peanoEvalRaw] at hsat


end

end Papers.arxiv_2604_19475
