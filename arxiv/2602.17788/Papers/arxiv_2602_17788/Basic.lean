module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fariha Iftikhar, Gábor P. Nagy,
   "Enumeration of Nilpotent Loops by Orbit Counting", arXiv:2602.17788v1,
   https://arxiv.org/abs/2602.17788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Nilpotent
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.TFAE

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.GroupTheory.FiniteAbelian.PrimePowerRank

/-!
# Central Extensions, Exactness, and Nilpotency Decomposition of Finite Loops

Formalization of Section 2 of *Enumeration of Nilpotent Loops by Orbit Counting*
(`arXiv:2602.17788v1`): isomorphism classes of finite loops and central extension pairs `(L, A)`
of `F` by `A`, exact/nonexact/unstretched/stretched extensions (`IsPExact`, `IsPNonexact`,
`IsUnstretched`, `IsStretchedTowards`, `QExact`, `QNonexact`), the canonical embedding of exact
extensions into `QClassPrimePow F p d`, characterizations of stretched and nonexact central
extensions, central nilpotency decomposition by `p`-center cardinality, and the corrected
inclusion-exclusion formula for centrally nilpotent loops of order `20`.

## Main declarations

- `BundledLoop`, `BundledLoop.Carrier`, `BundledLoop.ofLoop`, `LoopIsoClass`, `LoopIsoClass.of`,
  `LoopIsoClass.ofEquiv`, `LoopIsoClass.rep`: isomorphism classes of finite loops of order `m`.
- `BundledCentralExtPair`, `BundledCentralExtPair.of`, `QClass`, `QClass.of`, `QClass.of_eq_iff`,
  `QClassPrimePow`, `QClass.equivQClassPrimePow`: isomorphism classes of central extensions of `F`
  by an abelian group `A` (and by elementary abelian `p`-groups).
- `IsPExact`, `IsPNonexact`, `IsUnstretched`, `IsStretchedTowards`, `QExact`, `QExactStretched`,
  `qExactToQClass`, `qExactToQClass_injective`, `QNonexact`, `compl_range_qExactToQClass`:
  exactness, nonexactness, and stretchedness of central extensions.
- `exists_ne_one_centerTorsion_quotient_iff`, `isStretchedTowards_iff_of_isPExact`,
  `nonexact_tfae`: quotient characterizations of stretched and nonexact extensions.
- `NPL`, `nplFinset`, `NPLPrimePow`, `nplPrimePow_eq_empty_of_not_dvd`, `nplPrimePow_disjoint`,
  `nilpotent_decomposition`: nilpotent loop classes and exact-extension decomposition.
- `nplPrimePow_20_2_1_inter_2_2`, `nplPrimePow_20_2_1_inter_5_1`,
  `nplPrimePow_20_2_2_inter_5_1`, `npl_20_eq_union`, `natCard_npl_20`: repaired inclusion-exclusion
  identity for centrally nilpotent loops of order `20`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2602.17788v1`):
- Preliminaries on central extensions and `\mathbf{Q}(F, A)`, `\mathbf{Q}(F, p^d)`:
  `BundledCentralExtPair`, `QClass`, `QClassPrimePow`.
- Subsection 2.1 (`def:Q-exact` and equations `eq:Qbold-exact`–`eq:Qbold-nonexact`):
  `IsPExact`, `IsPNonexact`, `IsUnstretched`, `IsStretchedTowards`, `QExact`, `QExactStretched`,
  `qExactToQClass`, `QNonexact`, `compl_range_qExactToQClass`.
- Stretched and nonexact characterizations: `isStretchedTowards_iff_of_isPExact`, `nonexact_tfae`.
- Subsection 2.2 (`\NPL(m)`, `\NPL(m, p^d)`, and `lem:nilpot-decomposition`):
  `NPL`, `NPLPrimePow`, `nplPrimePow_eq_empty_of_not_dvd`, `nplPrimePow_disjoint`,
  `nilpotent_decomposition`.
- Order-20 inclusion-exclusion identity: `natCard_npl_20`.
- Two discrepancies in Section 2 of `arXiv:2602.17788v1` are repaired here:
  `isStretchedTowards_iff_of_isPExact` restores both `IsPExact L p d` and `z ≠ 1` in Lemma 2.2,
  and `natCard_npl_20` proves `|NPL(20)| + 2 = |NPL(20, 2)| + |NPL(20, 4)| + |NPL(20, 5)|`,
  accounting for both `C_4 × C_5` and `C_2 × C_2 × C_5`.
-/

@[expose] public section

namespace Papers.arxiv_2602_17788

/-! ### 1. Bundled Finite Loops and Isomorphism Classes -/

section LoopTransport

/-- Transport a `Loop` structure along a bijection `e : L ≃ M`. -/
@[instance_reducible]
def transportLoop {L M : Type*} [Loop L] (e : L ≃ M) : Loop M where
  one := e 1
  mul x y := e (e.symm x * e.symm y)
  ldiv x y := e (Quasigroup.ldiv (e.symm x) (e.symm y))
  rdiv x y := e (Quasigroup.rdiv (e.symm x) (e.symm y))
  one_mul x := by change e (e.symm (e 1) * e.symm x) = x; simp
  mul_one x := by change e (e.symm x * e.symm (e 1)) = x; simp
  mul_ldiv_cancel x y := by
    change e (e.symm x * e.symm (e (Quasigroup.ldiv (e.symm x) (e.symm y)))) = y; simp
  ldiv_mul_cancel x y := by
    change e (Quasigroup.ldiv (e.symm x) (e.symm (e (e.symm x * e.symm y)))) = y; simp
  rdiv_mul_cancel x y := by
    change e (e.symm (e (Quasigroup.rdiv (e.symm x) (e.symm y))) * e.symm y) = x; simp
  mul_rdiv_cancel x y := by
    change e (Quasigroup.rdiv (e.symm (e (e.symm x * e.symm y))) (e.symm y)) = x; simp

/-- The bijection `e : L ≃ M` upgrades to a loop isomorphism `L ≃* M` for `transportLoop e`. -/
def transportLoopEquiv {L M : Type*} [Loop L] (e : L ≃ M) :
    let _ := transportLoop e
    L ≃* M :=
  let _ := transportLoop e
  { toEquiv := e
    map_mul' := fun x y ↦ by
      change e (x * y) = e (e.symm (e x) * e.symm (e y))
      simp }

end LoopTransport

/-- A finite loop of order `m` packaged as a `Loop` instance on `Fin m`. -/
@[ext]
structure BundledLoop (m : ℕ) where
  /-- The underlying `Loop` structure on `Fin m`. -/
  instLoop : Loop (Fin m)

namespace BundledLoop

/-- Underlying carrier type of a `BundledLoop m`, isolated from `Fin m` for unambiguous typeclass
resolution. -/
def Carrier {m : ℕ} (_B : BundledLoop m) : Type := Fin m

instance instLoopCarrier {m : ℕ} (B : BundledLoop m) : Loop B.Carrier := B.instLoop

instance instFintypeCarrier {m : ℕ} (B : BundledLoop m) : Fintype B.Carrier :=
  inferInstanceAs (Fintype (Fin m))

instance instDecidableEqCarrier {m : ℕ} (B : BundledLoop m) : DecidableEq B.Carrier :=
  inferInstanceAs (DecidableEq (Fin m))

theorem card_carrier {m : ℕ} (B : BundledLoop m) : Nat.card B.Carrier = m :=
  Nat.card_fin m

private theorem loop_ext {α : Type*} {L₁ L₂ : Loop α}
    (hone : @One.one α L₁.toOne = @One.one α L₂.toOne)
    (hmul : @Mul.mul α L₁.toMul = @Mul.mul α L₂.toMul)
    (hldiv : @Quasigroup.ldiv α L₁.toQuasigroup = @Quasigroup.ldiv α L₂.toQuasigroup)
    (hrdiv : @Quasigroup.rdiv α L₁.toQuasigroup = @Quasigroup.rdiv α L₂.toQuasigroup) :
    L₁ = L₂ := by
  have mul_eq : ∀ {a b : Mul α}, a.mul = b.mul → a = b := @fun a b h ↦ by
    cases a; cases b; cases h; rfl
  have one_eq : ∀ {a b : One α}, a.one = b.one → a = b := @fun a b h ↦ by
    cases a; cases b; cases h; rfl
  have qg_eq : ∀ {a b : Quasigroup α}, a.toMul = b.toMul → a.ldiv = b.ldiv →
      a.rdiv = b.rdiv → a = b := @fun a b hm hl hr ↦ by
    cases a; cases b; dsimp only at hm hl hr; subst hm hl hr; rfl
  cases L₁; cases L₂; congr 1
  · exact qg_eq (mul_eq hmul) hldiv hrdiv
  · exact one_eq hone

instance instFinite (m : ℕ) : Finite (BundledLoop m) := by
  let f : BundledLoop m →
      Fin m × (Fin m → Fin m → Fin m) × (Fin m → Fin m → Fin m) × (Fin m → Fin m → Fin m) :=
    fun B ↦ (@One.one _ B.instLoop.toOne, @Mul.mul _ B.instLoop.toMul,
      @Quasigroup.ldiv _ B.instLoop.toQuasigroup, @Quasigroup.rdiv _ B.instLoop.toQuasigroup)
  exact Finite.of_injective f fun B₁ B₂ h ↦ BundledLoop.ext (loop_ext (congrArg Prod.fst h)
    (congrArg (Prod.fst ∘ Prod.snd) h) (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h)
    (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) h))

/-- Transport any finite loop `L` of cardinality `m` to a `BundledLoop m`. -/
noncomputable def ofLoop {L : Type*} [Loop L] [Finite L] {m : ℕ} (h : Nat.card L = m) :
    BundledLoop m := ⟨transportLoop (Finite.equivFinOfCardEq h)⟩

/-- Loop isomorphism between `L` and `(BundledLoop.ofLoop h).Carrier`. -/
noncomputable def ofLoopEquiv {L : Type*} [Loop L] [Finite L] {m : ℕ} (h : Nat.card L = m) :
    L ≃* (ofLoop h).Carrier := transportLoopEquiv (Finite.equivFinOfCardEq h)

end BundledLoop

/-- Isomorphism equivalence relation on `BundledLoop m`. -/
def bundledLoopSetoid (m : ℕ) : Setoid (BundledLoop m) where
  r B₁ B₂ := Nonempty (B₁.Carrier ≃* B₂.Carrier)
  iseqv := ⟨fun _ ↦ ⟨MulEquiv.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of finite loops of order `m`. -/
def LoopIsoClass (m : ℕ) : Type := Quotient (bundledLoopSetoid m)

namespace LoopIsoClass

instance instFinite (m : ℕ) : Finite (LoopIsoClass m) := Quotient.finite (bundledLoopSetoid m)

/-- The isomorphism class `[L]` of a finite loop `L` of order `m`. -/
noncomputable def of (L : Type*) [Loop L] [Finite L] {m : ℕ} (h : Nat.card L = m) :
    LoopIsoClass m := Quotient.mk (bundledLoopSetoid m) (BundledLoop.ofLoop h)

/-- Two finite loops of order `m` represent the same `LoopIsoClass m` if and only if they are
isomorphic. -/
theorem ofEquiv {L₁ L₂ : Type*} [Loop L₁] [Loop L₂] [Finite L₁] [Finite L₂] {m : ℕ}
    (h₁ : Nat.card L₁ = m) (h₂ : Nat.card L₂ = m) :
    of L₁ h₁ = of L₂ h₂ ↔ Nonempty (L₁ ≃* L₂) :=
  Quotient.eq.trans
    ⟨fun ⟨e⟩ ↦ ⟨((BundledLoop.ofLoopEquiv h₁).trans e).trans (BundledLoop.ofLoopEquiv h₂).symm⟩,
     fun ⟨e⟩ ↦ ⟨((BundledLoop.ofLoopEquiv h₁).symm.trans e).trans (BundledLoop.ofLoopEquiv h₂)⟩⟩

/-- Chosen representative loop type of an isomorphism class `c : LoopIsoClass m`. -/
noncomputable def rep {m : ℕ} (c : LoopIsoClass m) : Type := (Quotient.out c).Carrier

noncomputable instance instLoopRep {m : ℕ} (c : LoopIsoClass m) : Loop c.rep :=
  (Quotient.out c).instLoop

noncomputable instance instFintypeRep {m : ℕ} (c : LoopIsoClass m) : Fintype c.rep :=
  inferInstanceAs (Fintype (Quotient.out c).Carrier)

noncomputable instance instDecidableEqRep {m : ℕ} (c : LoopIsoClass m) : DecidableEq c.rep :=
  inferInstanceAs (DecidableEq (Quotient.out c).Carrier)

theorem card_rep {m : ℕ} (c : LoopIsoClass m) : Nat.card c.rep = m :=
  BundledLoop.card_carrier (Quotient.out c)

@[simp]
theorem of_rep {m : ℕ} (c : LoopIsoClass m) : of c.rep (card_rep c) = c := by
  have h1 : of c.rep (card_rep c) = Quotient.mk (bundledLoopSetoid m) (Quotient.out c) :=
    Quotient.eq.mpr ⟨(BundledLoop.ofLoopEquiv (card_rep c)).symm⟩
  exact h1.trans (Quotient.out_eq c)

theorem nonempty_mulEquiv_rep_iff {m : ℕ} (c : LoopIsoClass m) {L : Type*} [Loop L] [Finite L]
    (h : Nat.card L = m) : Nonempty (c.rep ≃* L) ↔ c = of L h := by
  conv_rhs => rw [← of_rep c]
  rw [ofEquiv]

end LoopIsoClass

/-! ### 2. Central Extension Pairs `(L, A)` and `\boldQ(F, A)` -/

/-- A representative pair `(L, K)` of a central extension of a finite loop `F` by a finite
abelian group `A`. -/
structure BundledCentralExtPair (F : Type*) [Loop F] [Finite F]
    (A : Type*) [AddCommGroup A] [Finite A] where
  /-- Underlying bundled loop of order `Nat.card F * Nat.card A`. -/
  loop : BundledLoop (Nat.card F * Nat.card A)
  /-- Central subloop `K ⊆ Z(L)`. -/
  sub : Set loop.Carrier
  /-- Proof that `sub` is a subloop. -/
  isSubloop : Loop.IsSubloop sub
  /-- Proof that `sub ⊆ Loop.center loop.Carrier`. -/
  subset_center : sub ⊆ Loop.center loop.Carrier
  /-- Isomorphism between `Multiplicative A` and the subloop `sub`. -/
  sub_iso : Nonempty (let _ := Loop.subloopLoop loop.Carrier isSubloop; Multiplicative A ≃* sub)
  /-- Isomorphism between the quotient `L / K` and `F`. -/
  quot_iso : Nonempty
    (Loop.Quotient sub (Loop.isNormalSubloop_of_subset_center isSubloop subset_center) ≃* F)

namespace BundledCentralExtPair

private theorem ext_loop_sub {F : Type*} [Loop F] [Finite F]
    {A : Type*} [AddCommGroup A] [Finite A] {P₁ P₂ : BundledCentralExtPair F A}
    (hloop : P₁.loop = P₂.loop)
    (hsub : (P₁.sub : Set (Fin (Nat.card F * Nat.card A))) =
      (P₂.sub : Set (Fin (Nat.card F * Nat.card A)))) : P₁ = P₂ := by
  rcases P₁ with ⟨l1, s1, _, _, _, _⟩; rcases P₂ with ⟨l2, s2, _, _, _, _⟩
  dsimp only at hloop hsub; subst hloop; have hs : s1 = s2 := hsub; subst hs; rfl

instance instFinite (F : Type*) [Loop F] [Finite F]
    (A : Type*) [AddCommGroup A] [Finite A] : Finite (BundledCentralExtPair F A) :=
  let f : BundledCentralExtPair F A →
      BundledLoop (Nat.card F * Nat.card A) × Set (Fin (Nat.card F * Nat.card A)) :=
    fun P ↦ (P.loop, (P.sub : Set (Fin (Nat.card F * Nat.card A))))
  Finite.of_injective f fun _ _ h ↦ ext_loop_sub (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Any central extension `(L, K)` of a finite loop `F` by a finite abelian group `A` is finite
of cardinality `Nat.card F * Nat.card A`. -/
theorem natCard_eq_of_centralExt {F : Type*} [Loop F] [Finite F]
    {A : Type*} [AddCommGroup A] [Finite A] {L : Type*} [Loop L] {K : Set L}
    (hsub : Loop.IsSubloop K) (hZ : K ⊆ Loop.center L)
    (hK : Nonempty (let _ := Loop.subloopLoop L hsub; Multiplicative A ≃* K))
    (hQ : Nonempty (Loop.Quotient K (Loop.isNormalSubloop_of_subset_center hsub hZ) ≃* F)) :
    Finite L ∧ Nat.card L = Nat.card F * Nat.card A := by
  let _ := Loop.subloopLoop L hsub
  obtain ⟨eK⟩ := hK; obtain ⟨eQ⟩ := hQ
  have hN := Loop.isNormalSubloop_of_subset_center hsub hZ
  have hfinQ : Finite (Loop.Quotient K hN) := Equiv.finite_iff eQ.toEquiv |>.mpr inferInstance
  have hfinK : Finite K := Equiv.finite_iff eK.toEquiv.symm |>.mpr inferInstance
  have hfinL : Finite L := Equiv.finite_iff hN.quotientProdEquiv |>.mpr inferInstance
  let _ : Finite L := hfinL
  refine ⟨hfinL, ?_⟩
  rw [hN.natCard_eq_quotient_mul, Nat.card_congr eQ.toEquiv, Nat.card_congr eK.toEquiv.symm,
    Nat.card_congr Multiplicative.toAdd]

/-- Package an arbitrary central extension `(L, K)` of `F` by `A` as a
`BundledCentralExtPair F A`. -/
noncomputable def of {F : Type*} [Loop F] [Finite F] {A : Type*} [AddCommGroup A] [Finite A]
    (L : Type*) [Loop L] (K : Set L) (hsub : Loop.IsSubloop K) (hZ : K ⊆ Loop.center L)
    (hK : Nonempty (let _ := Loop.subloopLoop L hsub; Multiplicative A ≃* K))
    (hQ : Nonempty
      (Loop.Quotient K (Loop.isNormalSubloop_of_subset_center hsub hZ) ≃* F)) :
    BundledCentralExtPair F A :=
  let hfin := natCard_eq_of_centralExt hsub hZ hK hQ
  let _ : Finite L := hfin.1
  let e : L ≃* (BundledLoop.ofLoop hfin.2).Carrier := BundledLoop.ofLoopEquiv hfin.2
  have hsub' : Loop.IsSubloop (e '' K) :=
    ⟨⟨1, hsub.one_mem, map_one e⟩,
      by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x * y, hsub.mul_mem hx hy, map_mul e x y⟩,
      by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
         exact ⟨Quasigroup.ldiv x y, hsub.ldiv_mem hx hy, Loop.map_ldiv e.toMonoidHom x y⟩,
      by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
         exact ⟨Quasigroup.rdiv x y, hsub.rdiv_mem hx hy, Loop.map_rdiv e.toMonoidHom x y⟩⟩
  have hZ' : e '' K ⊆ Loop.center (BundledLoop.ofLoop hfin.2).Carrier := by
    rintro _ ⟨x, hx, rfl⟩; exact (Loop.map_mem_center_iff e x).mpr (hZ hx)
  let _ := Loop.subloopLoop L hsub
  let _ := Loop.subloopLoop (BundledLoop.ofLoop hfin.2).Carrier hsub'
  have heK : K ≃* (e '' K) :=
    { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, by rcases y.2 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1) }
  { loop := BundledLoop.ofLoop hfin.2, sub := e '' K, isSubloop := hsub', subset_center := hZ'
    sub_iso := hK.map fun φ ↦ φ.trans heK
    quot_iso := hQ.map fun ψ ↦
      (Loop.Quotient.congr (Loop.isNormalSubloop_of_subset_center hsub hZ)
        (Loop.isNormalSubloop_of_subset_center hsub' hZ') e rfl).symm.trans ψ }

theorem image_symm_eq {L₁ L₂ : Type*} [Mul L₁] [Mul L₂] (e : L₁ ≃* L₂) (S : Set L₁)
    (T : Set L₂) (h : e '' S = T) : e.symm '' T = S := by
  rw [← h]
  ext x; constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
  · intro hx; exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩

end BundledCentralExtPair

/-- Pair-isomorphism equivalence relation on `BundledCentralExtPair F A`:
`∃ φ : L₁ ≃* L₂, φ '' K₁ = K₂`. -/
def bundledCentralExtPairSetoid (F : Type*) [Loop F] [Finite F]
    (A : Type*) [AddCommGroup A] [Finite A] : Setoid (BundledCentralExtPair F A) where
  r P₁ P₂ := ∃ φ : P₁.loop.Carrier ≃* P₂.loop.Carrier, φ '' P₁.sub = P₂.sub
  iseqv :=
    { refl := fun P ↦ ⟨MulEquiv.refl _, Set.image_id P.sub⟩
      symm := fun ⟨φ, hφ⟩ ↦ ⟨φ.symm, BundledCentralExtPair.image_symm_eq φ _ _ hφ⟩
      trans := fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ ⟨φ.trans ψ, by
        rw [← hψ, ← hφ]; ext z; simp only [Set.mem_image, MulEquiv.trans_apply]
        exact ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨φ x, ⟨x, hx, rfl⟩, hxz⟩,
          fun ⟨_, ⟨x, hx, rfl⟩, hyz⟩ ↦ ⟨x, hx, hyz⟩⟩⟩ }

/-- Isomorphism classes of central extensions `\boldQ(F, A)` of `F` by `A`. -/
def QClass (F : Type*) [Loop F] [Finite F] (A : Type*) [AddCommGroup A] [Finite A] : Type :=
  Quotient (bundledCentralExtPairSetoid F A)

namespace QClass

instance instFinite (F : Type*) [Loop F] [Finite F]
    (A : Type*) [AddCommGroup A] [Finite A] : Finite (QClass F A) :=
  Quotient.finite (bundledCentralExtPairSetoid F A)

/-- The extension class `[L, K] ∈ \boldQ(F, A)` of a central extension `(L, K)` of `F` by `A`. -/
noncomputable def of {F : Type*} [Loop F] [Finite F] {A : Type*} [AddCommGroup A] [Finite A]
    (L : Type*) [Loop L] (K : Set L) (hsub : Loop.IsSubloop K) (hZ : K ⊆ Loop.center L)
    (hK : Nonempty (let _ := Loop.subloopLoop L hsub; Multiplicative A ≃* K))
    (hQ : Nonempty
      (Loop.Quotient K (Loop.isNormalSubloop_of_subset_center hsub hZ) ≃* F)) :
    QClass F A :=
  Quotient.mk (bundledCentralExtPairSetoid F A) (BundledCentralExtPair.of L K hsub hZ hK hQ)

/-- Equivalence between `(L, K)` and its canonical representative `BundledCentralExtPair.of`. -/
theorem of_pair_equiv {F : Type*} [Loop F] [Finite F]
    {A : Type*} [AddCommGroup A] [Finite A] (L : Type*) [Loop L] (K : Set L)
    (hsub : Loop.IsSubloop K) (hZ : K ⊆ Loop.center L)
    (hK : Nonempty (let _ := Loop.subloopLoop L hsub; Multiplicative A ≃* K))
    (hQ : Nonempty (Loop.Quotient K (Loop.isNormalSubloop_of_subset_center hsub hZ) ≃* F)) :
    let P := BundledCentralExtPair.of L K hsub hZ hK hQ
    ∃ φ : L ≃* P.loop.Carrier, φ '' K = P.sub :=
  let hfin := BundledCentralExtPair.natCard_eq_of_centralExt hsub hZ hK hQ
  let _ : Finite L := hfin.1
  ⟨BundledLoop.ofLoopEquiv hfin.2, rfl⟩

/-- Two central extensions `(L₁, K₁)` and `(L₂, K₂)` define the same element of `\boldQ(F, A)` if
and only if there is a loop isomorphism `φ : L₁ ≃* L₂` sending `K₁` onto `K₂`. -/
theorem of_eq_iff {F : Type*} [Loop F] [Finite F] {A : Type*} [AddCommGroup A] [Finite A]
    {L₁ L₂ : Type*} [Loop L₁] [Loop L₂] (K₁ : Set L₁) (K₂ : Set L₂)
    (hsub₁ : Loop.IsSubloop K₁) (hZ₁ : K₁ ⊆ Loop.center L₁)
    (hK₁ : Nonempty (let _ := Loop.subloopLoop L₁ hsub₁; Multiplicative A ≃* K₁))
    (hQ₁ : Nonempty (Loop.Quotient K₁ (Loop.isNormalSubloop_of_subset_center hsub₁ hZ₁) ≃* F))
    (hsub₂ : Loop.IsSubloop K₂) (hZ₂ : K₂ ⊆ Loop.center L₂)
    (hK₂ : Nonempty (let _ := Loop.subloopLoop L₂ hsub₂; Multiplicative A ≃* K₂))
    (hQ₂ : Nonempty (Loop.Quotient K₂ (Loop.isNormalSubloop_of_subset_center hsub₂ hZ₂) ≃* F)) :
    of L₁ K₁ hsub₁ hZ₁ hK₁ hQ₁ = of L₂ K₂ hsub₂ hZ₂ hK₂ hQ₂ ↔
      ∃ φ : L₁ ≃* L₂, φ '' K₁ = K₂ := by
  obtain ⟨e₁, he₁⟩ := of_pair_equiv L₁ K₁ hsub₁ hZ₁ hK₁ hQ₁
  obtain ⟨e₂, he₂⟩ := of_pair_equiv L₂ K₂ hsub₂ hZ₂ hK₂ hQ₂
  refine Quotient.eq.trans ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · refine ⟨(e₁.trans φ).trans e₂.symm, ?_⟩
    ext y; simp only [Set.mem_image, MulEquiv.trans_apply]; constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : φ (e₁ x) ∈ (BundledCentralExtPair.of L₂ K₂ hsub₂ hZ₂ hK₂ hQ₂).sub :=
        hφ ▸ ⟨e₁ x, he₁ ▸ ⟨x, hx, rfl⟩, rfl⟩
      rw [← he₂] at hx'; rcases hx' with ⟨w, hw, hwe⟩; simpa [← hwe] using hw
    · intro hy
      have hy' : e₂ y ∈ φ '' (BundledCentralExtPair.of L₁ K₁ hsub₁ hZ₁ hK₁ hQ₁).sub :=
        hφ ▸ (he₂ ▸ ⟨y, hy, rfl⟩)
      rcases hy' with ⟨u, hu, huy⟩; rw [← he₁] at hu
      rcases hu with ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp [huy]⟩
  · refine ⟨(e₁.symm.trans φ).trans e₂, ?_⟩
    rw [← he₁, ← he₂]; ext z; simp only [Set.mem_image, MulEquiv.trans_apply]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨φ x, hφ ▸ ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨w, hw, rfl⟩; rw [← hφ] at hw; rcases hw with ⟨x, hx, rfl⟩
      exact ⟨e₁ x, ⟨x, hx, rfl⟩, by simp⟩

/-- A `BundledCentralExtPair` represents its own quotient class via `QClass.of`. -/
theorem of_self {F : Type*} [Loop F] [Finite F]
    {A : Type*} [AddCommGroup A] [Finite A] (P : BundledCentralExtPair F A) :
    of P.loop.Carrier P.sub P.isSubloop P.subset_center P.sub_iso P.quot_iso =
      Quotient.mk (bundledCentralExtPairSetoid F A) P := by
  obtain ⟨e, he⟩ := of_pair_equiv P.loop.Carrier P.sub P.isSubloop P.subset_center
    P.sub_iso P.quot_iso
  exact Quotient.eq.mpr ⟨e.symm, BundledCentralExtPair.image_symm_eq e _ _ he⟩

/-- Transfer `QClass F A` along a loop isomorphism `F₁ ≃* F₂`. -/
noncomputable def congrLeft {F₁ F₂ : Type*} [Loop F₁] [Finite F₁] [Loop F₂] [Finite F₂]
    (e : F₁ ≃* F₂) (A : Type*) [AddCommGroup A] [Finite A] : QClass F₁ A ≃ QClass F₂ A where
  toFun := Quotient.lift
    (fun P ↦ of P.loop.Carrier P.sub P.isSubloop P.subset_center P.sub_iso
      (P.quot_iso.map fun ψ ↦ ψ.trans e))
    fun P₁ P₂ ⟨φ, hφ⟩ ↦ (of_eq_iff P₁.sub P₂.sub _ _ _ _ _ _ _ _).mpr ⟨φ, hφ⟩
  invFun := Quotient.lift
    (fun P ↦ of P.loop.Carrier P.sub P.isSubloop P.subset_center P.sub_iso
      (P.quot_iso.map fun ψ ↦ ψ.trans e.symm))
    fun P₁ P₂ ⟨φ, hφ⟩ ↦ (of_eq_iff P₁.sub P₂.sub _ _ _ _ _ _ _ _).mpr ⟨φ, hφ⟩
  left_inv := Quotient.ind fun P ↦ by
    change Quotient.lift _ _ (of P.loop.Carrier P.sub _ _ _ _) = Quotient.mk _ P
    obtain ⟨e1, he1⟩ := of_pair_equiv P.loop.Carrier P.sub P.isSubloop P.subset_center
      P.sub_iso (P.quot_iso.map fun ψ ↦ ψ.trans e)
    simp only [of, Quotient.lift_mk]
    rw [← of_self P]
    exact (of_eq_iff _ P.sub _ _ _ _ _ _ _ _).mpr
      ⟨e1.symm, BundledCentralExtPair.image_symm_eq e1 _ _ he1⟩
  right_inv := Quotient.ind fun P ↦ by
    change Quotient.lift _ _ (of P.loop.Carrier P.sub _ _ _ _) = Quotient.mk _ P
    obtain ⟨e1, he1⟩ := of_pair_equiv P.loop.Carrier P.sub P.isSubloop P.subset_center
      P.sub_iso (P.quot_iso.map fun ψ ↦ ψ.trans e.symm)
    simp only [of, Quotient.lift_mk]
    rw [← of_self P]
    exact (of_eq_iff _ P.sub _ _ _ _ _ _ _ _).mpr
      ⟨e1.symm, BundledCentralExtPair.image_symm_eq e1 _ _ he1⟩

/-- Lift an additive isomorphism `A ≃+ B` to `Multiplicative A ≃* Multiplicative B`. -/
def mulEquivMultiplicative {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    Multiplicative A ≃* Multiplicative B where
  toFun x := Multiplicative.ofAdd (e (Multiplicative.toAdd x))
  invFun y := Multiplicative.ofAdd (e.symm (Multiplicative.toAdd y))
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by simp [toAdd_mul, map_add, ofAdd_add]

/-- Transport the subloop isomorphism of a `BundledCentralExtPair` along `A ≃+ B`. -/
theorem sub_iso_congr {F : Type*} [Loop F] [Finite F]
    {A B : Type*} [AddCommGroup A] [Finite A] [AddCommGroup B]
    (e : A ≃+ B) (P : BundledCentralExtPair F A) :
    Nonempty (let _ := Loop.subloopLoop P.loop.Carrier P.isSubloop; Multiplicative B ≃* P.sub) :=
  let _ := Loop.subloopLoop P.loop.Carrier P.isSubloop
  P.sub_iso.map fun ψ ↦ (mulEquivMultiplicative e.symm).trans ψ

/-- Transfer `QClass F A` along an additive isomorphism `A ≃+ B`. -/
noncomputable def congrRight (F : Type*) [Loop F] [Finite F]
    {A B : Type*} [AddCommGroup A] [Finite A] [AddCommGroup B] [Finite B]
    (e : A ≃+ B) : QClass F A ≃ QClass F B where
  toFun := Quotient.lift
    (fun P ↦ of P.loop.Carrier P.sub P.isSubloop P.subset_center
      (sub_iso_congr e P) P.quot_iso)
    fun P₁ P₂ ⟨φ, hφ⟩ ↦ (of_eq_iff P₁.sub P₂.sub _ _ _ _ _ _ _ _).mpr ⟨φ, hφ⟩
  invFun := Quotient.lift
    (fun P ↦ of P.loop.Carrier P.sub P.isSubloop P.subset_center
      (sub_iso_congr e.symm P) P.quot_iso)
    fun P₁ P₂ ⟨φ, hφ⟩ ↦ (of_eq_iff P₁.sub P₂.sub _ _ _ _ _ _ _ _).mpr ⟨φ, hφ⟩
  left_inv := Quotient.ind fun P ↦ by
    change Quotient.lift _ _ (of P.loop.Carrier P.sub _ _ _ _) = Quotient.mk _ P
    obtain ⟨e1, he1⟩ := of_pair_equiv P.loop.Carrier P.sub P.isSubloop P.subset_center
      (sub_iso_congr e P) P.quot_iso
    simp only [of, Quotient.lift_mk]; rw [← of_self P]
    exact (of_eq_iff _ P.sub _ _ _ _ _ _ _ _).mpr
      ⟨e1.symm, BundledCentralExtPair.image_symm_eq e1 _ _ he1⟩
  right_inv := Quotient.ind fun P ↦ by
    change Quotient.lift _ _ (of P.loop.Carrier P.sub _ _ _ _) = Quotient.mk _ P
    obtain ⟨e1, he1⟩ := of_pair_equiv P.loop.Carrier P.sub P.isSubloop P.subset_center
      (sub_iso_congr e.symm P) P.quot_iso
    simp only [of, Quotient.lift_mk]; rw [← of_self P]
    exact (of_eq_iff _ P.sub _ _ _ _ _ _ _ _).mpr
      ⟨e1.symm, BundledCentralExtPair.image_symm_eq e1 _ _ he1⟩

end QClass

/-- The set of isomorphism classes `\boldQ(F, p^d)` of central extensions of `F` by an elementary
abelian `p`-group of order `p^d`. -/
abbrev QClassPrimePow (F : Type*) [Loop F] [Finite F] (p d : ℕ) [Fact p.Prime] : Type :=
  QClass F (Fin d → ZMod p)

/-- Any finite elementary abelian `p`-group `A` of cardinality `p^d` is additively isomorphic to
`Fin d → ZMod p`. -/
theorem nonempty_addEquiv_fin_zmod {p d : ℕ} [hp : Fact p.Prime]
    {A : Type*} [AddCommGroup A]
    (hpA : ∀ a : A, p • a = 0) (hcard : Nat.card A = p ^ d) :
    Nonempty (A ≃+ (Fin d → ZMod p)) := by
  have hpow : ∀ x : A, p ^ 1 • x = 0 := fun x ↦ by simpa [pow_one] using hpA x
  have htor : AddSubgroup.torsionBy A (p : ℤ) = ⊤ := by
    ext x
    rw [AddSubgroup.torsionBy.nsmul_iff, hpA x]
    simp
  have hcardp : Nat.card (AddSubgroup.torsionBy A (p : ℤ)) = p ^ d := by
    rw [htor, ← hcard]
    exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  obtain ⟨e⟩ := TauCeti.AddCommGroup.nonempty_addEquiv_pi_zmod_primePow hp.out hpow
    (by simpa [mul_one] using hcard) hcardp
  exact ⟨e.trans (AddEquiv.piCongrRight fun _ ↦ (ZMod.ringEquivCongr (pow_one p)).toAddEquiv)⟩

/-- Any finite elementary abelian `p`-group `A` of cardinality `p^d` identifies `\boldQ(F, A)`
with `QClassPrimePow F p d`. -/
noncomputable def QClass.equivQClassPrimePow (F : Type*) [Loop F] [Finite F]
    {A : Type*} [AddCommGroup A] [Finite A] {p d : ℕ} [Fact p.Prime]
    (hpA : ∀ a : A, p • a = 0) (hcard : Nat.card A = p ^ d) :
    QClass F A ≃ QClassPrimePow F p d :=
  QClass.congrRight F (nonempty_addEquiv_fin_zmod hpA hcard).some

private theorem powLeft_eq_one_of_mem_sub {L : Type*} [Loop L] {A : Set L}
    (hsub : Loop.IsSubloop A) (hZ : A ⊆ Loop.center L) {p d : ℕ} [Fact p.Prime]
    (hA : Nonempty (let _ := Loop.subloopLoop L hsub; Multiplicative (Fin d → ZMod p) ≃* A))
    {a : L} (ha : a ∈ A) : Loop.powLeft L a p = 1 := by
  let _ := Loop.subloopNucleusGroup L hsub (hZ.trans fun _ hz ↦ hz.1)
  obtain ⟨φ⟩ := hA
  let v : Fin d → ZMod p := Multiplicative.toAdd (φ.symm ⟨a, ha⟩)
  have hpv : p • v = 0 := by ext i; simp
  have h1 : (Multiplicative.ofAdd v) ^ p = 1 := by rw [← ofAdd_nsmul, hpv, ofAdd_zero]
  have h2 : (⟨a, ha⟩ : A) ^ p = 1 := by
    have hφv : φ (Multiplicative.ofAdd v) = ⟨a, ha⟩ := by simp [v]
    have hmap_pow : ∀ (u : Multiplicative (Fin d → ZMod p)) (k : ℕ),
        φ (u ^ k) = (φ u) ^ k := fun u k ↦ by
      induction k with
      | zero => rw [pow_zero, pow_zero]; exact φ.map_one
      | succ k ih => rw [pow_succ, pow_succ]; exact (φ.map_mul (u ^ k) u).trans (by rw [ih])
    rw [← hφv, ← hmap_pow, h1, map_one]
  have hcoe : ∀ k : ℕ, ((⟨a, ha⟩ : A) ^ k : A).1 = Loop.powLeft L a k := fun k ↦ by
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k ih => rw [pow_succ, Loop.powLeft_succ, ← ih]; rfl
  rw [← hcoe p, h2]; rfl

/-- Any central extension subloop of order `p^d` lies in `Z_p(L)`. -/
theorem BundledCentralExtPair.sub_subset_centerTorsionSet {F : Type*} [Loop F] [Finite F]
    {p d : ℕ} [Fact p.Prime] (P : BundledCentralExtPair F (Fin d → ZMod p)) :
    P.sub ⊆ Loop.centerTorsionSet P.loop.Carrier p :=
  fun _ hx ↦
    ⟨P.subset_center hx, powLeft_eq_one_of_mem_sub P.isSubloop P.subset_center P.sub_iso hx⟩

/-! ### 3. Exact, Nonexact, Unstretched, and Stretched Extensions -/

private theorem image_centerTorsionSet_eq {L₁ L₂ : Type*} [Loop L₁] [Loop L₂]
    (e : L₁ ≃* L₂) (p : ℕ) :
    e '' Loop.centerTorsionSet L₁ p = Loop.centerTorsionSet L₂ p := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact (Loop.map_mem_centerTorsionSet_iff e p x).mpr hx
  · intro hy; obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, (Loop.map_mem_centerTorsionSet_iff e p x).mp hy, rfl⟩

section ExactnessDefs

/-- A loop `L` is `p^d`-exact if `|Z_p(L)| = p^d`. -/
def IsPExact (L : Type*) [Loop L] (p d : ℕ) : Prop :=
  Nat.card (Loop.centerTorsion L p) = p ^ d

/-- A loop `L` is `p^d`-nonexact if `|Z_p(L)| > p^d`. -/
def IsPNonexact (L : Type*) [Loop L] (p d : ℕ) : Prop :=
  p ^ d < Nat.card (Loop.centerTorsion L p)

/-- A finite loop `L` is `p^d`-unstretched if `|Z_p(L)| = p^d` and `|Z(L)| = p^d`. -/
def IsUnstretched (L : Type*) [Loop L] (p d : ℕ) : Prop :=
  IsPExact L p d ∧ Nat.card (Loop.center L) = p ^ d

/-- A finite loop `L` is `p^d`-exact and stretched towards `r` if `|Z_p(L)| = p^d` and
`|Z_r(L)| > 1`. -/
def IsStretchedTowards (L : Type*) [Loop L] (p d r : ℕ) : Prop :=
  IsPExact L p d ∧ 1 < Nat.card (Loop.centerTorsion L r)

theorem isPExact_def (L : Type*) [Loop L] (p d : ℕ) :
    IsPExact L p d = (Nat.card (Loop.centerTorsion L p) = p ^ d) := rfl

theorem isPNonexact_def (L : Type*) [Loop L] (p d : ℕ) :
    IsPNonexact L p d = (p ^ d < Nat.card (Loop.centerTorsion L p)) := rfl

theorem isUnstretched_def (L : Type*) [Loop L] (p d : ℕ) :
    IsUnstretched L p d = (IsPExact L p d ∧ Nat.card (Loop.center L) = p ^ d) := rfl

theorem isStretchedTowards_def (L : Type*) [Loop L] (p d r : ℕ) :
    IsStretchedTowards L p d r = (IsPExact L p d ∧ 1 < Nat.card (Loop.centerTorsion L r)) := rfl

theorem IsPExact.of_equiv {L₁ L₂ : Type*} [Loop L₁] [Loop L₂]
    (e : L₁ ≃* L₂) {p d : ℕ} (h : IsPExact L₁ p d) : IsPExact L₂ p d :=
  (Nat.card_congr (Loop.centerTorsionEquiv e p).toEquiv).symm.trans h

theorem IsPNonexact.of_equiv {L₁ L₂ : Type*} [Loop L₁] [Loop L₂]
    (e : L₁ ≃* L₂) {p d : ℕ} (h : IsPNonexact L₁ p d) : IsPNonexact L₂ p d := by
  rw [isPNonexact_def, ← Nat.card_congr (Loop.centerTorsionEquiv e p).toEquiv]; exact h

theorem IsUnstretched.of_equiv {L₁ L₂ : Type*} [Loop L₁] [Loop L₂]
    (e : L₁ ≃* L₂) {p d : ℕ} (h : IsUnstretched L₁ p d) : IsUnstretched L₂ p d := by
  let _ := Loop.centerGroup L₁; let _ := Loop.centerGroup L₂
  exact ⟨h.1.of_equiv e, (Nat.card_congr (Loop.centerGroupEquiv e).toEquiv).symm.trans h.2⟩

theorem IsStretchedTowards.of_equiv {L₁ L₂ : Type*} [Loop L₁] [Loop L₂]
    (e : L₁ ≃* L₂) {p d r : ℕ} (h : IsStretchedTowards L₁ p d r) : IsStretchedTowards L₂ p d r :=
  ⟨h.1.of_equiv e, by rw [← Nat.card_congr (Loop.centerTorsionEquiv e r).toEquiv]; exact h.2⟩

end ExactnessDefs

/-- The subset `\boldQexact(F, p^d)` of isomorphism classes `[L]` with `|Z_p(L)| = p^d` and
`L / Z_p(L) ≃* F`. -/
def QExact (F : Type*) [Loop F] (p d : ℕ) :
    Set (LoopIsoClass (Nat.card F * p ^ d)) :=
  { c | Quotient.liftOn c
      (fun B ↦ IsPExact B.Carrier p d ∧
        Nonempty (Loop.Quotient (Loop.centerTorsionSet B.Carrier p)
          (Loop.isNormalSubloop_centerTorsionSet B.Carrier p) ≃* F))
      (fun B₁ B₂ ⟨e⟩ ↦ propext <| by
        have hQ := Loop.Quotient.congr (Loop.isNormalSubloop_centerTorsionSet B₁.Carrier p)
          (Loop.isNormalSubloop_centerTorsionSet B₂.Carrier p) e (image_centerTorsionSet_eq e p)
        exact ⟨fun ⟨h1, ⟨h2⟩⟩ ↦ ⟨h1.of_equiv e, ⟨hQ.symm.trans h2⟩⟩,
          fun ⟨h1, ⟨h2⟩⟩ ↦ ⟨h1.of_equiv e.symm, ⟨hQ.trans h2⟩⟩⟩) }

@[simp]
theorem mem_QExact_of_iff {F : Type*} [Loop F] (p d : ℕ)
    (L : Type*) [Loop L] [Finite L] (h : Nat.card L = Nat.card F * p ^ d) :
    LoopIsoClass.of L h ∈ QExact F p d ↔
      IsPExact L p d ∧
        Nonempty (Loop.Quotient (Loop.centerTorsionSet L p)
          (Loop.isNormalSubloop_centerTorsionSet L p) ≃* F) := by
  change (IsPExact (BundledLoop.ofLoop h).Carrier p d ∧ _) ↔ _
  let e := BundledLoop.ofLoopEquiv h
  have hQ := Loop.Quotient.congr (Loop.isNormalSubloop_centerTorsionSet L p)
    (Loop.isNormalSubloop_centerTorsionSet (BundledLoop.ofLoop h).Carrier p) e
    (image_centerTorsionSet_eq e p)
  exact ⟨fun ⟨h1, ⟨h2⟩⟩ ↦ ⟨h1.of_equiv e.symm, ⟨hQ.trans h2⟩⟩,
    fun ⟨h1, ⟨h2⟩⟩ ↦ ⟨h1.of_equiv e, ⟨hQ.symm.trans h2⟩⟩⟩

/-- Transfer `QExact F₁ p d` along a loop isomorphism `F₁ ≃* F₂`. -/
noncomputable def QExact.equivOfMulEquiv {F₁ F₂ : Type*} [Loop F₁] [Loop F₂]
    (e : F₁ ≃* F₂) (p d : ℕ) : QExact F₁ p d ≃ QExact F₂ p d where
  toFun c :=
    ⟨LoopIsoClass.of c.1.rep (by rw [LoopIsoClass.card_rep, Nat.card_congr e.toEquiv]), by
      rw [mem_QExact_of_iff]
      have hc := c.2
      rw [← LoopIsoClass.of_rep c.1, mem_QExact_of_iff] at hc
      exact ⟨hc.1, hc.2.map fun ψ ↦ ψ.trans e⟩⟩
  invFun c :=
    ⟨LoopIsoClass.of c.1.rep (by rw [LoopIsoClass.card_rep, Nat.card_congr e.toEquiv]), by
      rw [mem_QExact_of_iff]
      have hc := c.2
      rw [← LoopIsoClass.of_rep c.1, mem_QExact_of_iff] at hc
      exact ⟨hc.1, hc.2.map fun ψ ↦ ψ.trans e.symm⟩⟩
  left_inv c := Subtype.ext <| by
    dsimp only; conv_rhs => rw [← LoopIsoClass.of_rep c.1]
    rw [LoopIsoClass.ofEquiv]
    exact (LoopIsoClass.nonempty_mulEquiv_rep_iff (LoopIsoClass.of c.1.rep _) _).mpr rfl
  right_inv c := Subtype.ext <| by
    dsimp only; conv_rhs => rw [← LoopIsoClass.of_rep c.1]
    rw [LoopIsoClass.ofEquiv]
    exact (LoopIsoClass.nonempty_mulEquiv_rep_iff (LoopIsoClass.of c.1.rep _) _).mpr rfl

/-- The stretched exact extensions `\boldQexact(F, p^d; r-stretched)`. -/
def QExactStretched (F : Type*) [Loop F] (p d r : ℕ) :
    Set (LoopIsoClass (Nat.card F * p ^ d)) :=
  { c ∈ QExact F p d | Quotient.liftOn c
      (fun B ↦ Loop.centerTorsionSet B.Carrier r ≠ {1})
      (fun B₁ B₂ ⟨e⟩ ↦ propext <| by
        have hiff : ∀ {L₁ L₂ : Type} [Loop L₁] [Loop L₂] (φ : L₁ ≃* L₂),
            Loop.centerTorsionSet L₁ r = {1} → Loop.centerTorsionSet L₂ r = {1} := by
          intro L₁ L₂ _ _ φ heq
          rw [← image_centerTorsionSet_eq φ r, heq]; ext y; simp [map_one]
        exact ⟨fun hne heq ↦ hne (hiff e.symm heq), fun hne heq ↦ hne (hiff e heq)⟩) }

private theorem centerTorsionSet_ne_singleton_iff {L : Type*} [Loop L] (r : ℕ) :
    Loop.centerTorsionSet L r ≠ {1} ↔ ∃ u ∈ Loop.centerTorsionSet L r, u ≠ 1 := by
  constructor
  · intro hne; by_contra h; push Not at h
    exact hne (Set.eq_singleton_iff_unique_mem.mpr
      ⟨(Loop.isSubloop_centerTorsionSet L r).one_mem, h⟩)
  · rintro ⟨u, hu, hu1⟩ heq; rw [heq, Set.mem_singleton_iff] at hu; exact hu1 hu

private theorem one_lt_natCard_centerTorsion_iff {L : Type*} [Loop L] [Finite L] (r : ℕ) :
    1 < Nat.card (Loop.centerTorsion L r) ↔ Loop.centerTorsionSet L r ≠ {1} := by
  rw [← Loop.natCard_centerTorsionSet_eq L r, Finite.one_lt_card_iff_nontrivial,
    centerTorsionSet_ne_singleton_iff]
  classical
  exact ⟨fun ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ ↦ if h : x = 1 then
      ⟨y, hy, fun hy1 ↦ hxy (Subtype.ext (h.trans hy1.symm))⟩
    else ⟨x, hx, h⟩,
    fun ⟨x, hx, h1⟩ ↦ ⟨⟨x, hx⟩, ⟨1, (Loop.isSubloop_centerTorsionSet L r).one_mem⟩,
      fun h ↦ h1 (congrArg Subtype.val h)⟩⟩

/-- Any `p^d`-exact finite loop `L` has `p`-torsion center `Z_p(L)` isomorphic to
`Multiplicative (Fin d → ZMod p)`. -/
noncomputable def centerTorsionSetEquivFinZMod {L : Type*} [Loop L]
    {p d : ℕ} [hp : Fact p.Prime] (hex : IsPExact L p d) :
    let _ := Loop.subloopLoop L (Loop.isSubloop_centerTorsionSet L p)
    Multiplicative (Fin d → ZMod p) ≃* Loop.centerTorsionSet L p := by
  intro _
  let _ := Loop.centerGroup L
  let hEA := Loop.centerTorsion_isElemAbelian L p
  let _ := hEA.commGroup
  let _ := hEA.moduleZMod
  have hpow : ∀ z : Additive ↥(Loop.centerTorsion L p), p • z = 0 := fun z ↦
    Additive.toMul.injective (by simp [toMul_nsmul, hEA.coe_pow_eq_one])
  have hcard : Nat.card (Additive ↥(Loop.centerTorsion L p)) = p ^ d := by
    rw [Nat.card_congr Additive.toMul]; exact hex
  let e := (nonempty_addEquiv_fin_zmod hpow hcard).some
  exact
    { toFun := fun v ↦ (Loop.centerTorsionSetEquiv L p).symm
        (Additive.toMul (e.symm (Multiplicative.toAdd v)))
      invFun := fun z ↦ Multiplicative.ofAdd (e (Additive.ofMul (Loop.centerTorsionSetEquiv L p z)))
      left_inv := fun v ↦ by simp
      right_inv := fun z ↦ by simp
      map_mul' := fun v₁ v₂ ↦ by simp [toAdd_mul, map_add, toMul_add]; rfl }

/-- Canonical embedding `\boldQexact(F, p^d) ↪ \boldQ(F, p^d)` sending `[L]` to `[L, Z_p(L)]`. -/
noncomputable def qExactToQClass (F : Type*) [Loop F] [Finite F] (p d : ℕ) [Fact p.Prime] :
    QExact F p d → QClassPrimePow F p d := fun c ↦
  have hc : IsPExact c.1.rep p d ∧
      Nonempty (Loop.Quotient (Loop.centerTorsionSet c.1.rep p)
        (Loop.isNormalSubloop_centerTorsionSet c.1.rep p) ≃* F) := by
    have h2 := c.2
    rw [← LoopIsoClass.of_rep c.1, mem_QExact_of_iff] at h2
    exact h2
  QClass.of c.1.rep (Loop.centerTorsionSet c.1.rep p)
    (Loop.isSubloop_centerTorsionSet c.1.rep p)
    (Loop.centerTorsionSet_subset_center c.1.rep p)
    ⟨centerTorsionSetEquivFinZMod hc.1⟩ hc.2

theorem qExactToQClass_of {F : Type*} [Loop F] [Finite F] (p d : ℕ) [Fact p.Prime]
    (L : Type*) [Loop L] [Finite L] (h : Nat.card L = Nat.card F * p ^ d)
    (hx : LoopIsoClass.of L h ∈ QExact F p d)
    (hK : Nonempty (let _ := Loop.subloopLoop L (Loop.isSubloop_centerTorsionSet L p)
      Multiplicative (Fin d → ZMod p) ≃* Loop.centerTorsionSet L p))
    (hQ : Nonempty (Loop.Quotient (Loop.centerTorsionSet L p)
      (Loop.isNormalSubloop_centerTorsionSet L p) ≃* F)) :
    qExactToQClass F p d ⟨LoopIsoClass.of L h, hx⟩ =
      QClass.of L (Loop.centerTorsionSet L p)
        (Loop.isSubloop_centerTorsionSet L p)
        (Loop.centerTorsionSet_subset_center L p) hK hQ := by
  dsimp only [qExactToQClass, QClassPrimePow]
  rw [QClass.of_eq_iff]
  obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff (LoopIsoClass.of L h) h).mpr rfl
  exact ⟨e, image_centerTorsionSet_eq e p⟩

/-- The canonical embedding `qExactToQClass` is injective. -/
theorem qExactToQClass_injective (F : Type*) [Loop F] [Finite F] (p d : ℕ) [Fact p.Prime] :
    Function.Injective (qExactToQClass F p d) := by
  rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
  dsimp only [qExactToQClass, QClassPrimePow] at heq
  rw [QClass.of_eq_iff] at heq
  rcases heq with ⟨φ, _⟩
  apply Subtype.ext
  dsimp only
  rw [← LoopIsoClass.of_rep c₁, ← LoopIsoClass.of_rep c₂, LoopIsoClass.ofEquiv]
  exact ⟨φ⟩

private theorem image_ssubset_iff {L₁ L₂ : Type*} [Mul L₁] [Mul L₂] (e : L₁ ≃* L₂)
    {A B : Set L₁} {C : Set L₂} (hC : e '' B = C) : e '' A ⊂ C ↔ A ⊂ B := by
  rw [← hC]
  exact ⟨fun ⟨hle, hne⟩ ↦ ⟨fun x hx ↦ by
        obtain ⟨y, hy, hyx⟩ := hle ⟨x, hx, rfl⟩; rwa [← e.injective hyx],
      fun hsub ↦ hne fun y ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨x, hsub hx, rfl⟩⟩,
    fun ⟨hle, hne⟩ ↦ ⟨Set.image_mono hle, fun hsub ↦ hne fun x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := hsub ⟨x, hx, rfl⟩; rwa [← e.injective hyx]⟩⟩

/-- The set of nonexact central extensions `\boldQnonexact(F, p^d)` in `\boldQ(F, p^d)`. -/
def QNonexact (F : Type*) [Loop F] [Finite F] (p d : ℕ) [Fact p.Prime] :
    Set (QClassPrimePow F p d) :=
  { q | Quotient.liftOn q
      (fun P ↦ P.sub ⊂ Loop.centerTorsionSet P.loop.Carrier p)
      (fun P₁ P₂ ⟨φ, hφ⟩ ↦ propext <| by
        rw [← hφ]; exact (image_ssubset_iff φ (image_centerTorsionSet_eq φ p)).symm) }

theorem mem_QNonexact_of_iff {F : Type*} [Loop F] [Finite F] {p d : ℕ} [Fact p.Prime]
    {L : Type*} [Loop L] (K : Set L) (hsub : Loop.IsSubloop K) (hZ : K ⊆ Loop.center L)
    (hK : Nonempty (let _ := Loop.subloopLoop L hsub; Multiplicative (Fin d → ZMod p) ≃* K))
    (hQ : Nonempty (Loop.Quotient K (Loop.isNormalSubloop_of_subset_center hsub hZ) ≃* F)) :
    QClass.of L K hsub hZ hK hQ ∈ QNonexact F p d ↔ K ⊂ Loop.centerTorsionSet L p := by
  change (BundledCentralExtPair.of L K hsub hZ hK hQ).sub ⊂ _ ↔ _
  obtain ⟨e, he⟩ := QClass.of_pair_equiv L K hsub hZ hK hQ
  rw [← he]; exact image_ssubset_iff e (image_centerTorsionSet_eq e p)

/-- `\boldQ(F, p^d) \ \boldQexact(F, p^d) = \boldQnonexact(F, p^d)`. -/
theorem compl_range_qExactToQClass (F : Type*) [Loop F] [Finite F] (p d : ℕ) [hp : Fact p.Prime] :
    (Set.range (qExactToQClass F p d))ᶜ = QNonexact F p d := by
  ext q; induction q using Quotient.ind with | _ P =>
  change Quotient.mk (bundledCentralExtPairSetoid F (Fin d → ZMod p)) P ∉ _ ↔ _
  have hP_sub := BundledCentralExtPair.sub_subset_centerTorsionSet P
  rw [(QClass.of_self P).symm]
  change QClass.of P.loop.Carrier P.sub P.isSubloop P.subset_center P.sub_iso P.quot_iso ∉
      Set.range (qExactToQClass F p d) ↔
      QClass.of P.loop.Carrier P.sub P.isSubloop P.subset_center P.sub_iso P.quot_iso ∈
        QNonexact F p d
  rw [mem_QNonexact_of_iff]; constructor
  · intro hnot; refine ⟨hP_sub, fun hsup ↦ hnot ?_⟩
    have heq : P.sub = Loop.centerTorsionSet P.loop.Carrier p := Set.Subset.antisymm hP_sub hsup
    let _ := Loop.subloopLoop P.loop.Carrier P.isSubloop
    obtain ⟨φ⟩ := P.sub_iso
    have hcard_sub : Nat.card P.sub = p ^ d := by
      rw [Nat.card_congr φ.toEquiv.symm, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
        Nat.card_zmod, Nat.card_fin]
    have hex : IsPExact P.loop.Carrier p d := by
      rw [isPExact_def, ← Loop.natCard_centerTorsionSet_eq, ← heq]; exact hcard_sub
    have hQ' : Nonempty (Loop.Quotient (Loop.centerTorsionSet P.loop.Carrier p)
        (Loop.isNormalSubloop_centerTorsionSet P.loop.Carrier p) ≃* F) := by
      obtain ⟨ψ⟩ := P.quot_iso
      exact ⟨(Loop.Quotient.congr (Loop.isNormalSubloop_of_subset_center P.isSubloop
        P.subset_center) (Loop.isNormalSubloop_centerTorsionSet P.loop.Carrier p)
        (MulEquiv.refl _) (by simpa using heq)).symm.trans ψ⟩
    have hcardP : Nat.card P.loop.Carrier = Nat.card F * p ^ d := by
      rw [BundledLoop.card_carrier, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    have hc : LoopIsoClass.of P.loop.Carrier hcardP ∈ QExact F p d := by
      rw [mem_QExact_of_iff]; exact ⟨hex, hQ'⟩
    refine ⟨⟨LoopIsoClass.of P.loop.Carrier hcardP, hc⟩, ?_⟩
    rw [qExactToQClass_of (F := F) p d P.loop.Carrier hcardP hc
      ⟨centerTorsionSetEquivFinZMod hex⟩ hQ']
    dsimp only [QClassPrimePow]; rw [QClass.of_eq_iff]
    exact ⟨MulEquiv.refl _, by simpa using heq.symm⟩
  · rintro hss ⟨⟨c, hc⟩, hc_eq⟩
    have hc' := hc; rw [← LoopIsoClass.of_rep c, mem_QExact_of_iff] at hc'
    have hq_eq : qExactToQClass F p d ⟨c, hc⟩ =
        QClass.of c.rep (Loop.centerTorsionSet c.rep p)
          (Loop.isSubloop_centerTorsionSet c.rep p)
          (Loop.centerTorsionSet_subset_center c.rep p)
          ⟨centerTorsionSetEquivFinZMod hc'.1⟩ hc'.2 := by
      have h1 : (⟨c, hc⟩ : QExact F p d) = ⟨LoopIsoClass.of c.rep (LoopIsoClass.card_rep c),
          by rw [LoopIsoClass.of_rep]; exact hc⟩ := Subtype.ext (LoopIsoClass.of_rep c).symm
      rw [h1, qExactToQClass_of]
    rw [hq_eq] at hc_eq; dsimp only [QClassPrimePow] at hc_eq; rw [QClass.of_eq_iff] at hc_eq
    rcases hc_eq with ⟨φ, hφ⟩; rw [image_centerTorsionSet_eq φ p] at hφ
    exact hss.2 (le_of_eq hφ)

/-! #### Repaired `lem:stretched` and `lem:nonexact` -/

private theorem powLeft_mem_center {L : Type*} [Loop L] {x : L} (hx : x ∈ Loop.center L) (k : ℕ) :
    Loop.powLeft L x k ∈ Loop.center L := by
  induction k with
  | zero => exact Loop.one_mem_center
  | succ k ih => rw [Loop.powLeft_succ]; exact Loop.mul_mem_center ih hx

private theorem powLeft_mul_of_mem_center {L : Type*} [Loop L] {x : L}
    (hx : x ∈ Loop.center L) (a b : ℕ) :
    Loop.powLeft L x (a * b) = Loop.powLeft L (Loop.powLeft L x a) b := by
  let _ := Loop.centerGroup L
  have h1 : (⟨x, hx⟩ : Loop.center L) ^ (a * b) = ((⟨x, hx⟩ : Loop.center L) ^ a) ^ b :=
    pow_mul _ a b
  simpa only [Loop.coe_pow_centerGroup] using congrArg Subtype.val h1

private theorem mem_center_of_surjective {L F : Type*} [Loop L] [Loop F]
    (π : L →* F) (hsurj : Function.Surjective π) {x : L} (hx : x ∈ Loop.center L) :
    π x ∈ Loop.center F := by
  have hxn := Loop.mem_nucleus_iff.mp hx.1
  rw [Loop.mem_center_iff, Loop.mem_nucleus_iff]
  refine ⟨⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩, fun u ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := hsurj u; obtain ⟨z, rfl⟩ := hsurj v; simp only [← map_mul]; rw [hxn.1]
  · obtain ⟨y, rfl⟩ := hsurj u; obtain ⟨z, rfl⟩ := hsurj v; simp only [← map_mul]; rw [hxn.2.1]
  · obtain ⟨y, rfl⟩ := hsurj u; obtain ⟨z, rfl⟩ := hsurj v; simp only [← map_mul]; rw [hxn.2.2]
  · obtain ⟨y, rfl⟩ := hsurj u; simp only [← map_mul]; rw [hx.2]

private theorem eq_one_of_pow_coprime {G : Type*} [Group G] {x : G} {p r : ℕ}
    (hcop : p.Coprime r) (hp : x ^ p = 1) (hr : x ^ r = 1) : x = 1 := by
  have hdvd : orderOf x ∣ p.gcd r := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hp)
    (orderOf_dvd_of_pow_eq_one hr)
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
  exact orderOf_eq_one_iff.mp hdvd

/-- Characterization of `Z_r(L) ≠ {1}` for a central extension `(L, A)` of `F` by `C_p^d`
(`p ≠ r` distinct primes). -/
theorem exists_ne_one_centerTorsion_quotient_iff {F L : Type*} [Loop F] [Loop L]
    {p d r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] (hpr : p ≠ r)
    {A : Set L} (hsub : Loop.IsSubloop A) (hZ : A ⊆ Loop.center L)
    (hA : Nonempty (let _ := Loop.subloopLoop L hsub; Multiplicative (Fin d → ZMod p) ≃* A))
    (eQ : Loop.Quotient A (Loop.isNormalSubloop_of_subset_center hsub hZ) ≃* F) :
    (∃ u ∈ Loop.centerTorsionSet L r, u ≠ 1) ↔
      ∃ z ∈ Loop.centerTorsionSet F r, z ≠ 1 ∧
        ∀ u : L, eQ (Loop.Quotient.mk' (Loop.isNormalSubloop_of_subset_center hsub hZ) u) = z →
          u ∈ Loop.center L := by
  let hN := Loop.isNormalSubloop_of_subset_center hsub hZ
  let π : L →* F := eQ.toMonoidHom.comp (Loop.Quotient.mk' hN)
  have hπ_surj : Function.Surjective π := eQ.surjective.comp (Loop.Quotient.mk'_surjective hN)
  have hker : ∀ x : L, π x = 1 ↔ x ∈ A := fun x ↦ by
    change eQ (Loop.Quotient.mk' hN x) = 1 ↔ x ∈ A
    rw [← map_one eQ, eQ.apply_eq_iff_eq, Loop.Quotient.mk'_eq_one_iff]
  have hcop : p.Coprime r := (Nat.coprime_primes hp.out hr.out).mpr hpr
  constructor
  · rintro ⟨u, hu, hu1⟩
    have hu_not_A : u ∉ A := fun huA ↦ by
      let _ := Loop.centerGroup L
      have hp' : (⟨u, hu.1⟩ : Loop.center L) ^ p = 1 :=
        Subtype.ext (by simpa using powLeft_eq_one_of_mem_sub hsub hZ hA huA)
      have hr' : (⟨u, hu.1⟩ : Loop.center L) ^ r = 1 := Subtype.ext (by simpa using hu.2)
      exact hu1 (congrArg Subtype.val (eq_one_of_pow_coprime hcop hp' hr'))
    refine ⟨π u, ⟨mem_center_of_surjective π hπ_surj hu.1,
      by rw [← Loop.map_powLeft π u r, hu.2, map_one]⟩,
      fun h1 ↦ hu_not_A ((hker u).mp h1), fun v hv ↦ ?_⟩
    have hdiv : Quasigroup.ldiv u v ∈ A := by
      change π v = π u at hv; rw [← hker, Loop.map_ldiv, hv, Loop.ldiv_self]
    rw [(Quasigroup.mul_ldiv_cancel u v).symm]; exact Loop.mul_mem_center hu.1 (hZ hdiv)
  · rintro ⟨z, hz, hz1, hcoset⟩
    obtain ⟨u, rfl⟩ := hπ_surj z; have huZ : u ∈ Loop.center L := hcoset u rfl
    have hpow_rp : Loop.powLeft L (Loop.powLeft L u p) r = 1 := by
      rw [← powLeft_mul_of_mem_center huZ p r, mul_comm, powLeft_mul_of_mem_center huZ r p]
      exact powLeft_eq_one_of_mem_sub hsub hZ hA (by rw [← hker, Loop.map_powLeft, hz.2])
    refine ⟨Loop.powLeft L u p, ⟨powLeft_mem_center huZ p, hpow_rp⟩, fun hup1 ↦ ?_⟩
    let _ := Loop.centerGroup F
    have hp' : (⟨π u, hz.1⟩ : Loop.center F) ^ p = 1 :=
      Subtype.ext (by simpa using by rw [← Loop.map_powLeft π u p, hup1, map_one])
    have hr' : (⟨π u, hz.1⟩ : Loop.center F) ^ r = 1 := Subtype.ext (by simpa using hz.2)
    exact hz1 (congrArg Subtype.val (eq_one_of_pow_coprime hcop hp' hr'))

/-- Repaired stretched-extension lemma (`lem:stretched` of `arXiv:2602.17788v1`, adding the
missing `IsPExact L p d` and `z ≠ 1` hypotheses): for a `p^d`-exact central extension `(L, A)` of
`F` by `C_p^d` and a prime `r ≠ p`, `L` is `r`-stretched if and only if some nontrivial element
`z ∈ Z_r(F) \ {1}` has its full coset contained in `Z(L)`. -/
theorem isStretchedTowards_iff_of_isPExact {F L : Type*} [Loop F] [Loop L] [Finite L]
    {p d r : ℕ} [Fact p.Prime] [Fact r.Prime] (hpr : p ≠ r) (hex : IsPExact L p d)
    {A : Set L} (hsub : Loop.IsSubloop A) (hZ : A ⊆ Loop.center L)
    (hA : Nonempty (let _ := Loop.subloopLoop L hsub; Multiplicative (Fin d → ZMod p) ≃* A))
    (eQ : Loop.Quotient A (Loop.isNormalSubloop_of_subset_center hsub hZ) ≃* F) :
    IsStretchedTowards L p d r ↔
      ∃ z ∈ Loop.centerTorsionSet F r, z ≠ 1 ∧
        ∀ u : L, eQ (Loop.Quotient.mk' (Loop.isNormalSubloop_of_subset_center hsub hZ) u) = z →
          u ∈ Loop.center L := by
  rw [isStretchedTowards_def, and_iff_right hex, one_lt_natCard_centerTorsion_iff r,
    centerTorsionSet_ne_singleton_iff]
  exact exists_ne_one_centerTorsion_quotient_iff hpr hsub hZ hA eQ

/-- Characterization of nonexact central extensions (`lem:nonexact` of `arXiv:2602.17788v1`). -/
theorem nonexact_tfae {F L : Type*} [Loop F] [Finite F] [Loop L]
    {p d : ℕ} [Fact p.Prime]
    {A : Set L} (hsub : Loop.IsSubloop A) (hZ : A ⊆ Loop.center L)
    (hA : Nonempty (let _ := Loop.subloopLoop L hsub; Multiplicative (Fin d → ZMod p) ≃* A))
    (eQ : Loop.Quotient A (Loop.isNormalSubloop_of_subset_center hsub hZ) ≃* F) :
    let π : L →* F := eQ.toMonoidHom.comp
      (Loop.Quotient.mk' (Loop.isNormalSubloop_of_subset_center hsub hZ))
    [ QClass.of L A hsub hZ hA ⟨eQ⟩ ∈ QNonexact F p d,
      A ⊂ Loop.centerTorsionSet L p,
      π '' Loop.centerTorsionSet L p ⊆ Loop.centerTorsionSet F p ∧
        π '' Loop.centerTorsionSet L p ≠ {1},
      ∃ z ∈ Loop.centerTorsionSet F p, z ≠ 1 ∧
        ∀ u : L, π u = z → u ∈ Loop.centerTorsionSet L p ].TFAE := by
  intro π
  have hπ_surj : Function.Surjective π := eQ.surjective.comp (Loop.Quotient.mk'_surjective _)
  have hker : ∀ x : L, π x = 1 ↔ x ∈ A := fun x ↦ by
    change eQ (Loop.Quotient.mk' (Loop.isNormalSubloop_of_subset_center hsub hZ) x) = 1 ↔ x ∈ A
    rw [← map_one eQ, eQ.apply_eq_iff_eq, Loop.Quotient.mk'_eq_one_iff]
  have himg_sub : π '' Loop.centerTorsionSet L p ⊆ Loop.centerTorsionSet F p := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨mem_center_of_surjective π hπ_surj hu.1, by rw [← Loop.map_powLeft π u p, hu.2, map_one]⟩
  have hA_sub : A ⊆ Loop.centerTorsionSet L p := fun a ha ↦
    ⟨hZ ha, powLeft_eq_one_of_mem_sub hsub hZ hA ha⟩
  tfae_have 1 ↔ 2 := mem_QNonexact_of_iff A hsub hZ hA ⟨eQ⟩
  tfae_have 2 → 3 := fun hss ↦ ⟨himg_sub, fun heq ↦ by
    have hnot : ∃ u ∈ Loop.centerTorsionSet L p, u ∉ A := by
      by_contra h; push Not at h; exact hss.2 h
    obtain ⟨u, hu, huA⟩ := hnot
    have h1 : π u ∈ ({1} : Set F) := heq ▸ ⟨u, hu, rfl⟩
    rw [Set.mem_singleton_iff, hker] at h1; exact huA h1⟩
  tfae_have 3 → 4 := fun ⟨_, hne⟩ ↦ by
    have hex : ∃ z ∈ π '' Loop.centerTorsionSet L p, z ≠ 1 := by
      by_contra h; push Not at h
      exact hne (Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨1, (Loop.isSubloop_centerTorsionSet L p).one_mem, map_one π⟩, h⟩)
    obtain ⟨z, ⟨u, hu, rfl⟩, hz1⟩ := hex
    refine ⟨π u, himg_sub ⟨u, hu, rfl⟩, hz1, fun v hv ↦ ?_⟩
    have hdiv : Quasigroup.ldiv u v ∈ A := by rw [← hker, Loop.map_ldiv, hv, Loop.ldiv_self]
    rw [(Quasigroup.mul_ldiv_cancel u v).symm]
    exact (Loop.isSubloop_centerTorsionSet L p).mul_mem hu (hA_sub hdiv)
  tfae_have 4 → 2 := fun ⟨z, _, hz1, hcoset⟩ ↦ by
    obtain ⟨u, rfl⟩ := hπ_surj z
    exact ⟨hA_sub, fun hle ↦ hz1 ((hker u).mpr (hle (hcoset u rfl)))⟩
  tfae_finish

/-! ### 4. Nilpotent Loops and Decomposition (`lem:nilpot-decomposition`) -/

/-- The set `\NPL(m)` of isomorphism classes of centrally nilpotent loops of order `m`. -/
def NPL (m : ℕ) : Set (LoopIsoClass m) :=
  { c | Quotient.liftOn c (fun B ↦ Loop.IsCentrallyNilpotent B.Carrier)
      (fun _ _ ⟨e⟩ ↦ propext ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩) }

@[simp]
theorem mem_NPL_of_iff (m : ℕ) (L : Type*) [Loop L] [Finite L] (h : Nat.card L = m) :
    LoopIsoClass.of L h ∈ NPL m ↔ Loop.IsCentrallyNilpotent L := by
  change Loop.IsCentrallyNilpotent (BundledLoop.ofLoop h).Carrier ↔ Loop.IsCentrallyNilpotent L
  exact ⟨fun hn ↦ hn.of_equiv (BundledLoop.ofLoopEquiv h).symm,
    fun hn ↦ hn.of_equiv (BundledLoop.ofLoopEquiv h)⟩

/-- Finite set of isomorphism classes in `\NPL(m)`. -/
noncomputable def nplFinset (m : ℕ) : Finset (LoopIsoClass m) :=
  (NPL m).toFinite.toFinset

@[simp]
theorem mem_nplFinset_iff (m : ℕ) (c : LoopIsoClass m) : c ∈ nplFinset m ↔ c ∈ NPL m :=
  Set.Finite.mem_toFinset _

/-- The subset `\NPL(m, p^d)` of centrally nilpotent loops of order `m` with `|Z_p(L)| = p^d`. -/
def NPLPrimePow (m p d : ℕ) : Set (LoopIsoClass m) :=
  { c ∈ NPL m | Quotient.liftOn c (fun B ↦ IsPExact B.Carrier p d)
      (fun _ _ ⟨e⟩ ↦ propext ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩) }

@[simp]
theorem mem_NPLPrimePow_of_iff (m p d : ℕ) (L : Type*) [Loop L] [Finite L] (h : Nat.card L = m) :
    LoopIsoClass.of L h ∈ NPLPrimePow m p d ↔ Loop.IsCentrallyNilpotent L ∧ IsPExact L p d := by
  change (LoopIsoClass.of L h ∈ NPL m ∧ IsPExact (BundledLoop.ofLoop h).Carrier p d) ↔ _
  rw [mem_NPL_of_iff]
  exact and_congr_right fun _ ↦
    ⟨fun hex ↦ hex.of_equiv (BundledLoop.ofLoopEquiv h).symm,
      fun hex ↦ hex.of_equiv (BundledLoop.ofLoopEquiv h)⟩

/-- If `p ^ d` does not divide `m`, then `\NPL(m, p^d) = ∅`. -/
theorem nplPrimePow_eq_empty_of_not_dvd {m p d : ℕ} (hdvd : ¬ p ^ d ∣ m) :
    NPLPrimePow m p d = ∅ := by
  ext c; rw [Set.mem_empty_iff_false, iff_false]; intro hc
  rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc
  have h1 : p ^ d ∣ Nat.card c.rep := by
    rw [← hc.2, ← Loop.natCard_centerTorsionSet_eq]
    exact (Loop.isNormalSubloop_centerTorsionSet c.rep p).natCard_dvd
  rw [LoopIsoClass.card_rep] at h1; exact hdvd h1

/-- For `p` prime (indeed `1 < p`) and `d₁ ≠ d₂`, `\NPL(m, p^{d₁})` and `\NPL(m, p^{d₂})` are
disjoint. -/
theorem nplPrimePow_disjoint {m p d₁ d₂ : ℕ} (hp : 1 < p) (hne : d₁ ≠ d₂) :
    Disjoint (NPLPrimePow m p d₁) (NPLPrimePow m p d₂) := by
  rw [Set.disjoint_left]; intro c hc₁ hc₂
  rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc₁ hc₂
  exact hne (Nat.pow_right_injective hp (hc₁.2.symm.trans hc₂.2))

private theorem isExtension_centerTorsionSet_quotient (L : Type*) [Loop L] (p : ℕ) :
    let _ := Loop.subloopLoop L (Loop.isSubloop_centerTorsionSet L p)
    let i : Loop.centerTorsionSet L p →* L :=
      { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    Loop.IsExtension i (Loop.Quotient.mk' (Loop.isNormalSubloop_centerTorsionSet L p)) := by
  intro _ i
  refine ⟨Subtype.val_injective, Loop.Quotient.mk'_surjective _, Set.ext fun x ↦ ?_⟩
  change x ∈ Set.range i ↔
    Loop.Quotient.mk' (Loop.isNormalSubloop_centerTorsionSet L p) x = 1
  rw [Loop.Quotient.mk'_eq_one_iff]
  exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

private theorem qExact_heq_of_eq {m' p d : ℕ} {F₁ F₂ : LoopIsoClass m'} (h : F₁ = F₂)
    (q₁ : QExact F₁.rep p d) (q₂ : QExact F₂.rep p d)
    (hrep : Nonempty (q₁.1.rep ≃* q₂.1.rep)) : HEq q₁ q₂ := by
  subst h; refine heq_of_eq (Subtype.ext ?_)
  rw [← LoopIsoClass.of_rep q₁.1, ← LoopIsoClass.of_rep q₂.1, LoopIsoClass.ofEquiv]; exact hrep

private theorem finiteQuotient {L : Type*} [Loop L] [Finite L] (N : Set L)
    (hN : Loop.IsNormalSubloop N) : Finite (Loop.Quotient N hN) :=
  Quotient.finite _

private noncomputable def nilpDecompToFun {m p d : ℕ} (hp : p.Prime) (hdvd : p ^ d ∣ m) :
    NPLPrimePow m p d → Σ F : nplFinset (m / p ^ d), QExact F.1.rep p d := fun ⟨c, hc⟩ ↦
  have hp_pos : 0 < p ^ d := pow_pos hp.pos d
  have hmul : (m / p ^ d) * p ^ d = m := Nat.div_mul_cancel hdvd
  have hc' : Loop.IsCentrallyNilpotent c.rep ∧ IsPExact c.rep p d := by
    rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc; exact hc
  let hN := Loop.isNormalSubloop_centerTorsionSet c.rep p
  let Q := Loop.Quotient (Loop.centerTorsionSet c.rep p) hN
  let _ : Finite Q := finiteQuotient _ hN
  have hcardQ : Nat.card Q = m / p ^ d := by
    have hmulQ := hN.natCard_eq_quotient_mul
    rw [LoopIsoClass.card_rep, Loop.natCard_centerTorsionSet_eq, hc'.2] at hmulQ
    exact Nat.eq_div_of_mul_eq_left hp_pos.ne' hmulQ.symm
  let F : LoopIsoClass (m / p ^ d) := LoopIsoClass.of Q hcardQ
  have hF : F ∈ nplFinset (m / p ^ d) := by
    dsimp only [F]; rw [mem_nplFinset_iff, mem_NPL_of_iff]; exact hc'.1.quotient hN
  have hcardL : Nat.card c.rep = Nat.card F.rep * p ^ d := by
    rw [LoopIsoClass.card_rep, LoopIsoClass.card_rep, hmul]
  have hq : LoopIsoClass.of c.rep hcardL ∈ QExact F.rep p d := by
    rw [mem_QExact_of_iff]
    exact ⟨hc'.2, ((LoopIsoClass.nonempty_mulEquiv_rep_iff F hcardQ).mpr rfl).map (·.symm)⟩
  ⟨⟨F, hF⟩, ⟨LoopIsoClass.of c.rep hcardL, hq⟩⟩

private noncomputable def nilpDecompInvFun {m p d : ℕ} (hdvd : p ^ d ∣ m)
    (y : Σ F : nplFinset (m / p ^ d), QExact F.1.rep p d) : NPLPrimePow m p d :=
  let F := y.1.1; have hF : F ∈ nplFinset (m / p ^ d) := y.1.2
  let q := y.2.1; have hq : q ∈ QExact F.rep p d := y.2.2
  have hmul : (m / p ^ d) * p ^ d = m := Nat.div_mul_cancel hdvd
  have hq_ex : IsPExact q.rep p d ∧
      Nonempty (Loop.Quotient (Loop.centerTorsionSet q.rep p)
        (Loop.isNormalSubloop_centerTorsionSet q.rep p) ≃* F.rep) := by
    rw [← LoopIsoClass.of_rep q, mem_QExact_of_iff] at hq; exact hq
  have hF_nil : Loop.IsCentrallyNilpotent F.rep := by
    rw [mem_nplFinset_iff, ← LoopIsoClass.of_rep F, mem_NPL_of_iff] at hF; exact hF
  have hcardq : Nat.card q.rep = m := by
    rw [LoopIsoClass.card_rep, LoopIsoClass.card_rep, hmul]
  have hnil : Loop.IsCentrallyNilpotent q.rep := by
    let _ := Loop.subloopLoop q.rep (Loop.isSubloop_centerTorsionSet q.rep p)
    let i : Loop.centerTorsionSet q.rep p →* q.rep :=
      { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hcent : Set.range i ⊆ Loop.center q.rep := by
      rintro _ ⟨x, rfl⟩; exact Loop.centerTorsionSet_subset_center q.rep p x.2
    obtain ⟨ψ⟩ := hq_ex.2
    exact Loop.IsCentrallyNilpotent.of_centralExtension
      (isExtension_centerTorsionSet_quotient q.rep p) hcent (hF_nil.of_equiv ψ.symm)
  ⟨LoopIsoClass.of q.rep hcardq, by
    rw [mem_NPLPrimePow_of_iff]; exact ⟨hnil, hq_ex.1⟩⟩

private theorem nilpDecompToFun_fst_val {m p d : ℕ} (hp : p.Prime) (hdvd : p ^ d ∣ m)
    (x : NPLPrimePow m p d)
    (hcard : Nat.card (Loop.Quotient (Loop.centerTorsionSet x.1.rep p)
      (Loop.isNormalSubloop_centerTorsionSet x.1.rep p)) = m / p ^ d) :
    (nilpDecompToFun hp hdvd x).1.1 =
      let _ : Finite (Loop.Quotient (Loop.centerTorsionSet x.1.rep p)
        (Loop.isNormalSubloop_centerTorsionSet x.1.rep p)) := finiteQuotient _ _
      LoopIsoClass.of (Loop.Quotient (Loop.centerTorsionSet x.1.rep p)
        (Loop.isNormalSubloop_centerTorsionSet x.1.rep p)) hcard := rfl

private theorem nilpDecompToFun_snd_val {m p d : ℕ} (hp : p.Prime) (hdvd : p ^ d ∣ m)
    (x : NPLPrimePow m p d)
    (hcard : Nat.card x.1.rep = Nat.card (nilpDecompToFun hp hdvd x).1.1.rep * p ^ d) :
    (nilpDecompToFun hp hdvd x).2.1 = LoopIsoClass.of x.1.rep hcard := rfl

/-- Nilpotent loop decomposition lemma (`lem:nilpot-decomposition` of `arXiv:2602.17788v1`):
for `p` prime and `p ^ d ∣ m`,
`|\NPL(m, p^d)| = ∑ F ∈ \NPL(m / p^d), |\boldQexact(F, p^d)|`. -/
theorem nilpotent_decomposition {m p d : ℕ} (hp : p.Prime) (hdvd : p ^ d ∣ m) :
    Nat.card (NPLPrimePow m p d) =
      ∑ F ∈ nplFinset (m / p ^ d), Nat.card (QExact F.rep p d) := by
  have hp_pos : 0 < p ^ d := pow_pos hp.pos d
  have hmul : (m / p ^ d) * p ^ d = m := Nat.div_mul_cancel hdvd
  have hleft : ∀ x : NPLPrimePow m p d,
      nilpDecompInvFun hdvd (nilpDecompToFun hp hdvd x) = x := by
    rintro ⟨c, hc⟩; apply Subtype.ext
    change LoopIsoClass.of (nilpDecompToFun hp hdvd ⟨c, hc⟩).2.1.rep _ = c
    conv_rhs => rw [← LoopIsoClass.of_rep c]
    rw [LoopIsoClass.ofEquiv]
    exact (LoopIsoClass.nonempty_mulEquiv_rep_iff
      (nilpDecompToFun hp hdvd ⟨c, hc⟩).2.1 _).mpr rfl
  have hright : ∀ y : Σ F : nplFinset (m / p ^ d), QExact F.1.rep p d,
      nilpDecompToFun hp hdvd (nilpDecompInvFun hdvd y) = y := by
    rintro ⟨⟨F, hF⟩, ⟨q, hq⟩⟩
    set x := nilpDecompInvFun hdvd ⟨⟨F, hF⟩, ⟨q, hq⟩⟩
    have hx1 : x.1 = LoopIsoClass.of q.rep
        (by rw [LoopIsoClass.card_rep, LoopIsoClass.card_rep, hmul]) := rfl
    have hq' := hq; rw [← LoopIsoClass.of_rep q, mem_QExact_of_iff] at hq'
    obtain ⟨ψ⟩ := hq'.2
    obtain ⟨φ⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff x.1 _).mpr hx1
    let hNx := Loop.isNormalSubloop_centerTorsionSet x.1.rep p
    let _ : Finite (Loop.Quotient (Loop.centerTorsionSet x.1.rep p) hNx) := finiteQuotient _ hNx
    have hex_x : Nat.card (Loop.centerTorsion x.1.rep p) = p ^ d := hq'.1.of_equiv φ.symm
    have hcardQ : Nat.card (Loop.Quotient (Loop.centerTorsionSet x.1.rep p) hNx) = m / p ^ d := by
      have hmulQ := hNx.natCard_eq_quotient_mul
      rw [LoopIsoClass.card_rep, Loop.natCard_centerTorsionSet_eq, hex_x] at hmulQ
      exact Nat.eq_div_of_mul_eq_left hp_pos.ne' hmulQ.symm
    have hF_eq : (nilpDecompToFun hp hdvd x).1.1 = F := by
      rw [nilpDecompToFun_fst_val hp hdvd x hcardQ]
      conv_rhs => rw [← LoopIsoClass.of_rep F]
      rw [LoopIsoClass.ofEquiv]
      exact ⟨(Loop.Quotient.congr hNx (Loop.isNormalSubloop_centerTorsionSet q.rep p)
        φ (image_centerTorsionSet_eq φ p)).trans ψ⟩
    refine Sigma.ext (Subtype.ext hF_eq) (qExact_heq_of_eq hF_eq _ _ ?_)
    have hcard_x : Nat.card x.1.rep =
        Nat.card (nilpDecompToFun hp hdvd x).1.1.rep * p ^ d := by
      rw [LoopIsoClass.card_rep, LoopIsoClass.card_rep, hmul]
    have h1 : (nilpDecompToFun hp hdvd x).2.1 = LoopIsoClass.of x.1.rep hcard_x :=
      nilpDecompToFun_snd_val hp hdvd x hcard_x
    obtain ⟨e1⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff (nilpDecompToFun hp hdvd x).2.1
      hcard_x).mpr h1
    exact ⟨e1.trans φ⟩
  let e : NPLPrimePow m p d ≃ Σ F : nplFinset (m / p ^ d), QExact F.1.rep p d :=
    { toFun := nilpDecompToFun hp hdvd, invFun := nilpDecompInvFun hdvd
      left_inv := hleft, right_inv := hright }
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_coe_sort (nplFinset (m / p ^ d)) (fun F ↦ Nat.card (QExact F.rep p d))

/-! ### 5. Repaired Inclusion-Exclusion Identity for Order `20` -/

private theorem card_c4c5 : Nat.card (Multiplicative (ZMod 4 × ZMod 5)) = 20 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

private theorem card_c2c2c5 :
    Nat.card (Multiplicative ((Fin 2 → ZMod 2) × ZMod 5)) = 20 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_fun, Nat.card_zmod,
    Nat.card_zmod, Nat.card_fin]
  norm_num

/-- Isomorphism class of the cyclic abelian group `C_4 × C_5` of order `20`. -/
noncomputable def loopClassC4C5 : LoopIsoClass 20 :=
  LoopIsoClass.of (Multiplicative (ZMod 4 × ZMod 5))
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod])

/-- Isomorphism class of the abelian group `C_2 × C_2 × C_5` of order `20`. -/
noncomputable def loopClassC2C2C5 : LoopIsoClass 20 :=
  LoopIsoClass.of (Multiplicative ((Fin 2 → ZMod 2) × ZMod 5))
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_fun, Nat.card_zmod,
      Nat.card_zmod, Nat.card_fin]; norm_num)

private theorem powLeft_eq_pow_of_group {G : Type*} [Group G] (x : G) (k : ℕ) :
    Loop.powLeft G x k = x ^ k := by
  induction k with
  | zero => rw [Loop.powLeft_zero, pow_zero]
  | succ k ih => rw [Loop.powLeft_succ, pow_succ, ih]

private theorem isPExact_commGroup_iff {G : Type*} [CommGroup G] (p d : ℕ) :
    IsPExact G p d ↔ Nat.card { x : G // x ^ p = 1 } = p ^ d := by
  rw [isPExact_def, ← Loop.natCard_centerTorsionSet_eq]
  have hmem : ∀ x : G, x ∈ Loop.centerTorsionSet G p ↔ x ^ p = 1 := fun x ↦ by
    rw [Loop.mem_centerTorsionSet_iff, Loop.center_group_eq, SetLike.mem_coe,
      Subgroup.center_eq_top, powLeft_eq_pow_of_group]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Subgroup.mem_top x, h⟩⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight hmem)]

private theorem isPExact_multiplicative {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] (p d : ℕ) (h : (Finset.univ.filter fun q : A ↦ p • q = 0).card = p ^ d) :
    IsPExact (Multiplicative A) p d := by
  rw [isPExact_commGroup_iff]
  have heq : { x : Multiplicative A // x ^ p = 1 } ≃ { q : A // p • q = 0 } :=
    { toFun := fun x ↦ ⟨Multiplicative.toAdd x.1, by
        simpa [← ofAdd_nsmul] using congrArg Multiplicative.toAdd x.2⟩
      invFun := fun q ↦ ⟨Multiplicative.ofAdd q.1, by rw [← ofAdd_nsmul, q.2, ofAdd_zero]⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]; exact h

private theorem isPExact_c4c5_2_1 : IsPExact (Multiplicative (ZMod 4 × ZMod 5)) 2 1 :=
  isPExact_multiplicative 2 1 (by decide)

private theorem isPExact_c4c5_5_1 : IsPExact (Multiplicative (ZMod 4 × ZMod 5)) 5 1 :=
  isPExact_multiplicative 5 1 (by decide)

private theorem isPExact_c2c2c5_2_2 :
    IsPExact (Multiplicative ((Fin 2 → ZMod 2) × ZMod 5)) 2 2 :=
  isPExact_multiplicative 2 2 (by decide)

private theorem isPExact_c2c2c5_5_1 :
    IsPExact (Multiplicative ((Fin 2 → ZMod 2) × ZMod 5)) 5 1 :=
  isPExact_multiplicative 5 1 (by decide)

private def mulProdEquiv (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    Multiplicative A × Multiplicative B ≃* Multiplicative (A × B) where
  toFun p := Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
  invFun q := (Multiplicative.ofAdd (Multiplicative.toAdd q).1,
    Multiplicative.ofAdd (Multiplicative.toAdd q).2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem eq_of_mul_eq_mul_of_pow_coprime {G : Type*} [CommGroup G]
    {a₁ a₂ b₁ b₂ : G} {p r : ℕ} (hcop : p.Coprime r)
    (ha1 : a₁ ^ p = 1) (ha2 : a₂ ^ p = 1) (hb1 : b₁ ^ r = 1) (hb2 : b₂ ^ r = 1)
    (h : a₁ * b₁ = a₂ * b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hinv : a₁ * a₂⁻¹ = b₂ * b₁⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, mul_right_comm, eq_mul_inv_iff_mul_eq, mul_comm b₂]; exact h
  have hxp : (a₁ * a₂⁻¹) ^ p = 1 := by rw [mul_pow, inv_pow, ha1, ha2, inv_one, mul_one]
  have hxr : (a₁ * a₂⁻¹) ^ r = 1 := by rw [hinv, mul_pow, inv_pow, hb2, hb1, inv_one, mul_one]
  have hx1 : a₁ * a₂⁻¹ = 1 := eq_one_of_pow_coprime hcop hxp hxr
  exact ⟨eq_of_mul_inv_eq_one hx1, (eq_of_mul_inv_eq_one (hinv ▸ hx1)).symm⟩

private theorem commGroup_order_20_iso {G : Type*} [CommGroup G] [Finite G]
    (hcard : Nat.card G = 20) :
    Nonempty (G ≃* Multiplicative (ZMod 4 × ZMod 5)) ∨
      Nonempty (G ≃* Multiplicative ((Fin 2 → ZMod 2) × ZMod 5)) := by
  let P2 : Subgroup G := (powMonoidHom 4 : G →* G).ker
  let P5 : Subgroup G := (powMonoidHom 5 : G →* G).ker
  let φ : P2 × P5 →* G :=
    { toFun := fun p ↦ p.1.1 * p.2.1, map_one' := mul_one 1
      map_mul' := fun _ _ ↦ mul_mul_mul_comm _ _ _ _ }
  have hinj : Function.Injective φ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    have ⟨ha, hb⟩ := eq_of_mul_eq_mul_of_pow_coprime (by decide : Nat.Coprime 4 5)
      a₁.2 a₂.2 b₁.2 b₂.2 h
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  have hsurj : Function.Surjective φ := fun g ↦ by
    have hg20 : g ^ 20 = 1 := hcard ▸ pow_card_eq_one'
    have hg5 : g ^ 5 ∈ P2 := by
      change (g ^ 5) ^ 4 = 1; rw [← pow_mul, show 5 * 4 = 20 by rfl, hg20]
    have hg4 : (g ^ 4)⁻¹ ∈ P5 := by
      change ((g ^ 4)⁻¹) ^ 5 = 1; rw [inv_pow, ← pow_mul, show 4 * 5 = 20 by rfl, hg20, inv_one]
    refine ⟨(⟨g ^ 5, hg5⟩, ⟨(g ^ 4)⁻¹, hg4⟩), ?_⟩
    change g ^ 5 * (g ^ 4)⁻¹ = g
    rw [show (5 : ℕ) = 1 + 4 by rfl, pow_add, pow_one, mul_assoc, mul_inv_cancel, mul_one]
  let e : P2 × P5 ≃* G := MulEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have hprod : Nat.card P2 * Nat.card P5 = 20 := by
    rw [← Nat.card_prod, Nat.card_congr e.toEquiv, hcard]
  have hP2 : IsPGroup 2 P2 := fun a ↦ ⟨2, Subtype.ext (by change (a.1 : G) ^ 4 = 1; exact a.2)⟩
  have hP5 : IsPGroup 5 P5 := fun b ↦ ⟨1, Subtype.ext (by change (b.1 : G) ^ 5 = 1; exact b.2)⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp hP2; obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp hP5
  rw [hi, hj] at hprod
  have hi_le : i ≤ 4 := by
    have h1 : 2 ^ i ≤ 20 := hprod ▸ Nat.le_mul_of_pos_right _ (pow_pos (by decide) j)
    by_contra hi5; have h32 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hj_le : j ≤ 1 := by
    have h1 : 5 ^ j ≤ 20 := hprod ▸ Nat.le_mul_of_pos_left _ (pow_pos (by decide) i)
    by_contra hj2; have h3 : 5 ^ 2 ≤ 5 ^ j := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hij : i = 2 ∧ j = 1 := by interval_cases i <;> interval_cases j <;> simp_all
  have hcard2 : Nat.card P2 = 4 := by rw [hi, hij.1]; norm_num
  have hcard5 : Nat.card P5 = 5 := by rw [hj, hij.2, pow_one]
  let e5 : P5 ≃* Multiplicative (ZMod 5) := mulEquivOfPrimeCardEq hcard5
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  by_cases hcyc : IsCyclic P2
  · left
    let e2 : P2 ≃* Multiplicative (ZMod 4) := mulEquivOfCyclicCardEq
      (by rw [hcard2, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    exact ⟨e.symm.trans ((e2.prodCongr e5).trans (mulProdEquiv (ZMod 4) (ZMod 5)))⟩
  · right
    have h22 : Nat.card P2 = 2 ^ 2 := by rw [hcard2]; norm_num
    have hexp : Monoid.exponent P2 = 2 :=
      (not_isCyclic_iff_exponent_eq_prime Nat.prime_two h22).mp hcyc
    have hpA : ∀ a : Additive P2, 2 • a = 0 := fun a ↦ Additive.toMul.injective <| by
      simpa [toMul_nsmul, ← hexp] using Monoid.pow_exponent_eq_one (Additive.toMul a)
    obtain ⟨e2a⟩ := nonempty_addEquiv_fin_zmod hpA ((Nat.card_congr Additive.toMul).trans h22)
    let e2 : P2 ≃* Multiplicative (Fin 2 → ZMod 2) :=
      { toFun := fun x ↦ Multiplicative.ofAdd (e2a (Additive.ofMul x))
        invFun := fun v ↦ Additive.toMul (e2a.symm (Multiplicative.toAdd v))
        left_inv := fun x ↦ by simp, right_inv := fun v ↦ by simp
        map_mul' := fun x y ↦ by simp [ofMul_mul, map_add, ofAdd_add] }
    exact ⟨e.symm.trans ((e2.prodCongr e5).trans (mulProdEquiv (Fin 2 → ZMod 2) (ZMod 5)))⟩

/-- `\NPL(20, 2^1) ∩ \NPL(20, 2^2) = ∅`. -/
theorem nplPrimePow_20_2_1_inter_2_2 :
    NPLPrimePow 20 2 1 ∩ NPLPrimePow 20 2 2 = ∅ :=
  (nplPrimePow_disjoint (m := 20) (p := 2) (by decide) (by decide)).inter_eq

private theorem card_quotient_center_le_two_of_pCenters {L : Type*} [Loop L] [Finite L]
    (hL20 : Nat.card L = 20) (d₁ d₂ : ℕ) (h1 : IsPExact L 2 d₁) (h2 : IsPExact L 5 d₂)
    (hge : 10 ≤ 2 ^ d₁ * 5 ^ d₂) :
    (∀ x y z : L, (x * y) * z = x * (y * z)) ∧ (∀ x y : L, x * y = y * x) := by
  let _ := Loop.centerGroup L
  let ψ : Loop.centerTorsion L 2 × Loop.centerTorsion L 5 →* Loop.center L :=
    { toFun := fun p ↦ p.1.1 * p.2.1, map_one' := mul_one 1
      map_mul' := fun p q ↦ by dsimp; exact mul_mul_mul_comm _ _ _ _ }
  have hinj : Function.Injective ψ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    have ⟨ha, hb⟩ := eq_of_mul_eq_mul_of_pow_coprime (by decide : Nat.Coprime 2 5)
      ((Loop.centerTorsion_isElemAbelian L 2).pow_eq_one a₁.2)
      ((Loop.centerTorsion_isElemAbelian L 2).pow_eq_one a₂.2)
      ((Loop.centerTorsion_isElemAbelian L 5).pow_eq_one b₁.2)
      ((Loop.centerTorsion_isElemAbelian L 5).pow_eq_one b₂.2) h
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  have hle : 2 ^ d₁ * 5 ^ d₂ ≤ Nat.card (Loop.center L) := by
    rw [← h1, ← h2, ← Nat.card_prod]; exact Nat.card_le_card_of_injective ψ hinj
  have hprod := Loop.isNormalSubloop_center.natCard_eq_quotient_mul (L := L)
  rw [hL20] at hprod
  have hq_le : Nat.card (Loop.Quotient (Loop.center L) Loop.isNormalSubloop_center) ≤ 2 := by
    have hmul_le :
        Nat.card (Loop.Quotient (Loop.center L) Loop.isNormalSubloop_center) * 10 ≤ 20 :=
      (Nat.mul_le_mul_left _ (hge.trans hle)).trans_eq hprod.symm
    omega
  exact Loop.card_quotient_center_le_two_imp_mul_assoc (Quotient.finite _) hq_le

/-- `\NPL(20, 2^1) ∩ \NPL(20, 5^1) = {[C_4 × C_5]}`. -/
theorem nplPrimePow_20_2_1_inter_5_1 :
    NPLPrimePow 20 2 1 ∩ NPLPrimePow 20 5 1 = {loopClassC4C5} := by
  ext c; rw [Set.mem_inter_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hc1, hc2⟩
    rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc1 hc2
    have hassoc := card_quotient_center_le_two_of_pCenters (LoopIsoClass.card_rep c) 1 1
      hc1.2 hc2.2 (by decide)
    let _ : Group c.rep := Loop.groupOfMulAssoc hassoc.1
    let _ : CommGroup c.rep := { __ := Loop.groupOfMulAssoc hassoc.1, mul_comm := hassoc.2 }
    rcases commGroup_order_20_iso (LoopIsoClass.card_rep c) with h | h
    · exact (LoopIsoClass.nonempty_mulEquiv_rep_iff c card_c4c5).mp h
    · obtain ⟨e⟩ := h; have h2 := hc1.2.of_equiv e
      rw [isPExact_def, isPExact_c2c2c5_2_2] at h2; omega
  · rintro rfl; refine ⟨?_, ?_⟩ <;> rw [loopClassC4C5, mem_NPLPrimePow_of_iff]
    · exact ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance, isPExact_c4c5_2_1⟩
    · exact ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance, isPExact_c4c5_5_1⟩

/-- `\NPL(20, 2^2) ∩ \NPL(20, 5^1) = {[C_2 × C_2 × C_5]}`. -/
theorem nplPrimePow_20_2_2_inter_5_1 :
    NPLPrimePow 20 2 2 ∩ NPLPrimePow 20 5 1 = {loopClassC2C2C5} := by
  ext c; rw [Set.mem_inter_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hc1, hc2⟩
    rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff] at hc1 hc2
    have hassoc := card_quotient_center_le_two_of_pCenters (LoopIsoClass.card_rep c) 2 1
      hc1.2 hc2.2 (by decide)
    let _ : Group c.rep := Loop.groupOfMulAssoc hassoc.1
    let _ : CommGroup c.rep := { __ := Loop.groupOfMulAssoc hassoc.1, mul_comm := hassoc.2 }
    rcases commGroup_order_20_iso (LoopIsoClass.card_rep c) with h | h
    · obtain ⟨e⟩ := h; have h2 := hc1.2.of_equiv e
      rw [isPExact_def, isPExact_c4c5_2_1] at h2; omega
    · exact (LoopIsoClass.nonempty_mulEquiv_rep_iff c card_c2c2c5).mp h
  · rintro rfl; refine ⟨?_, ?_⟩ <;> rw [loopClassC2C2C5, mem_NPLPrimePow_of_iff]
    · exact ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance, isPExact_c2c2c5_2_2⟩
    · exact ⟨Loop.isCentrallyNilpotent_group_iff.mpr inferInstance, isPExact_c2c2c5_5_1⟩

private theorem exists_primePow_centerTorsion_20 {L : Type*} [Loop L] [Finite L]
    (hL20 : Nat.card L = 20) {p : ℕ} [Fact p.Prime]
    (hdvd : p ∣ Nat.card (Loop.center L)) :
    ∃ d : ℕ, 1 ≤ d ∧ p ^ d ∣ 20 ∧ IsPExact L p d := by
  let _ := Loop.centerGroup L
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := Loop.center L) p hdvd
  have htor : 1 < Nat.card (Loop.centerTorsion L p) := by
    rw [Finite.one_lt_card_iff_nontrivial]
    have hw_mem : w ∈ Loop.centerTorsion L p := by
      rw [Loop.mem_centerTorsion_iff, ← Loop.coe_pow_centerGroup]
      exact congrArg Subtype.val (hw ▸ pow_orderOf_eq_one w)
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw; exact (Fact.out : p.Prime).ne_one hw.symm
    exact ⟨⟨⟨w, hw_mem⟩, 1, fun h ↦ hw1 (congrArg Subtype.val h)⟩⟩
  obtain ⟨d, hd⟩ := Loop.natCard_centerTorsion_eq_prime_pow L (p := p)
  have hdvd_p : p ^ d ∣ 20 := by
    rw [← hd, ← Loop.natCard_centerTorsionSet_eq]
    simpa only [hL20] using (Loop.isNormalSubloop_centerTorsionSet L p).natCard_dvd
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_zero : d = 0 := by omega
    subst hd_zero; rw [pow_zero] at hd; omega
  exact ⟨d, hd_pos, hdvd_p, hd⟩

/-- Every centrally nilpotent loop of order `20` belongs to
`\NPL(20, 2) ∪ \NPL(20, 4) ∪ \NPL(20, 5)`. -/
theorem npl_20_eq_union :
    NPL 20 = NPLPrimePow 20 2 1 ∪ NPLPrimePow 20 2 2 ∪ NPLPrimePow 20 5 1 := by
  apply Set.Subset.antisymm
  · intro c hc
    rw [← LoopIsoClass.of_rep c, mem_NPL_of_iff] at hc
    have hnt : Nontrivial c.rep :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [LoopIsoClass.card_rep]; decide)
    obtain ⟨z, hz, hz1⟩ := hc.nontrivial_center
    let _ := Loop.centerGroup c.rep
    have hntZ : Nontrivial (Loop.center c.rep) :=
      ⟨⟨⟨z, hz⟩, 1, fun h ↦ hz1 (congrArg Subtype.val h)⟩⟩
    have h1lt : 1 < Nat.card (Loop.center c.rep) := Finite.one_lt_card
    have hdvd : Nat.card (Loop.center c.rep) ∣ 20 := by
      simpa only [LoopIsoClass.card_rep] using Loop.isNormalSubloop_center.natCard_dvd (L := c.rep)
    have h25 : 2 ∣ Nat.card (Loop.center c.rep) ∨ 5 ∣ Nat.card (Loop.center c.rep) := by
      have hle : Nat.card (Loop.center c.rep) ≤ 20 := Nat.le_of_dvd (by decide) hdvd
      interval_cases hcardZ : Nat.card (Loop.center c.rep) <;> simp_all
    rcases h25 with h2 | h5
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨d, hd_pos, hdvd2, hd⟩ := exists_primePow_centerTorsion_20 (LoopIsoClass.card_rep c) h2
      have hd_le : d ≤ 4 := by
        have hle : 2 ^ d ≤ 20 := Nat.le_of_dvd (by decide) hdvd2
        by_contra hd5; have h32 : 2 ^ 5 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hd12 : d = 1 ∨ d = 2 := by interval_cases d <;> simp_all
      rcases hd12 with rfl | rfl
      · exact Or.inl (Or.inl (by
          rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hc, hd⟩))
      · exact Or.inl (Or.inr (by
          rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hc, hd⟩))
    · let : Fact (Nat.Prime 5) := ⟨by decide⟩
      obtain ⟨d, hd_pos, hdvd5, hd⟩ := exists_primePow_centerTorsion_20 (LoopIsoClass.card_rep c) h5
      have hd1 : d = 1 := by
        have hle : 5 ^ d ≤ 20 := Nat.le_of_dvd (by decide) hdvd5
        by_contra hne; have h25 : 5 ^ 2 ≤ 5 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      subst hd1
      exact Or.inr (by rw [← LoopIsoClass.of_rep c, mem_NPLPrimePow_of_iff]; exact ⟨hc, hd⟩)
  · rintro c ((hc | hc) | hc) <;> exact hc.1

private theorem natCard_set_eq_toFinset_card {α : Type*} [Finite α] (S : Set α) :
    Nat.card S = S.toFinite.toFinset.card := by
  have heq : ↥S ≃ ↥(S.toFinite.toFinset : Finset α) :=
    Equiv.subtypeEquivRight fun x ↦ (Set.Finite.mem_toFinset _).symm
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Repaired order-20 inclusion-exclusion identity (repairing `- 1` to `- 2` in Section 2 of
`arXiv:2602.17788v1`):
`|\NPL(20)| + 2 = |\NPL(20, 2)| + |\NPL(20, 4)| + |\NPL(20, 5)|`. -/
theorem natCard_npl_20 :
    Nat.card (NPL 20) + 2 =
      Nat.card (NPLPrimePow 20 2 1) + Nat.card (NPLPrimePow 20 2 2) +
        Nat.card (NPLPrimePow 20 5 1) := by
  classical
  let s1 := (NPLPrimePow 20 2 1).toFinite.toFinset
  let s2 := (NPLPrimePow 20 2 2).toFinite.toFinset
  let s3 := (NPLPrimePow 20 5 1).toFinite.toFinset
  have h12 : Disjoint s1 s2 := Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
    have hmem : c ∈ NPLPrimePow 20 2 1 ∩ NPLPrimePow 20 2 2 :=
      ⟨(Set.Finite.mem_toFinset _).mp hc1, (Set.Finite.mem_toFinset _).mp hc2⟩
    rw [nplPrimePow_20_2_1_inter_2_2] at hmem; exact hmem
  have h13 : s1 ∩ s3 = {loopClassC4C5} := by
    ext c
    rw [Finset.mem_inter, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, Finset.mem_singleton]
    have h := congrArg (c ∈ ·) nplPrimePow_20_2_1_inter_5_1
    simpa [Set.mem_inter_iff, Set.mem_singleton_iff] using h
  have h23 : s2 ∩ s3 = {loopClassC2C2C5} := by
    ext c
    rw [Finset.mem_inter, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, Finset.mem_singleton]
    have h := congrArg (c ∈ ·) nplPrimePow_20_2_2_inter_5_1
    simpa [Set.mem_inter_iff, Set.mem_singleton_iff] using h
  have hne : loopClassC4C5 ≠ loopClassC2C2C5 := fun heq ↦ by
    have h1 := (Finset.mem_inter.mp (h13 ▸ Finset.mem_singleton_self _)).1
    have h2 := (Finset.mem_inter.mp (h23 ▸ Finset.mem_singleton_self _)).1
    exact Finset.disjoint_left.mp h12 h1 (heq ▸ h2)
  have hunion : (NPL 20).toFinite.toFinset = s1 ∪ s2 ∪ s3 := by
    ext c; rw [Set.Finite.mem_toFinset, npl_20_eq_union]
    simp only [s1, s2, s3, Set.mem_union, Finset.mem_union, Set.Finite.mem_toFinset]
  have hcard123 := Finset.card_union_add_card_inter (s1 ∪ s2) s3
  rw [Finset.union_inter_distrib_right, h13, h23,
    Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne), Finset.card_singleton,
    Finset.card_singleton, Finset.card_union_of_disjoint h12, ← hunion] at hcard123
  rw [natCard_set_eq_toFinset_card (NPL 20), natCard_set_eq_toFinset_card (NPLPrimePow 20 2 1),
    natCard_set_eq_toFinset_card (NPLPrimePow 20 2 2),
    natCard_set_eq_toFinset_card (NPLPrimePow 20 5 1)]
  exact hcard123

end Papers.arxiv_2602_17788
