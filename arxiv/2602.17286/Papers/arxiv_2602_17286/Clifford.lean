module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Callum Barber, Nik Ruškuc, "Comparing
   Numbers of Diagonal Subsemigroups and Congruences for Semigroups", arXiv:2602.17286,
   https://arxiv.org/abs/2602.17286. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.CliffordCongruence
public import Mathlib.Algebra.Group.WithOne.Defs
public import Papers.arxiv_2602_17286.Basic

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DSC Coefficient Bounds for Clifford Semigroups

Diagonal subsemigroup pairs, the upper bound $0 < \chi(S) \le \chi(Y)$ for finite Clifford
semigroups $S = \mathcal{S}[Y; G_\alpha; \phi_{\alpha,\beta}]$, and the $G^1$ construction
witnessing diagonal subsemigroups outside the $\rho_{N,\tau}$ family and strict inequality
$\chi(G^1) < \chi(Y)$, following Section 4 of Barber and Ruškuc (`arXiv:2602.17286`).

The Scheiblich--Petrich--Howie classification of congruences on Clifford semigroups is imported
from `PaperLib.GroupTheory.Semigroup.CliffordCongruence`. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_17286.CliffordDiagPair`: diagonal subsemigroup pairs `(N, τ)` on a
  Clifford semigroup `StrongSemilattice B`, together with `CliffordDiagPair.toDiagSubsemigroup`,
  `CliffordDiagPair.toDiagSubsemigroup_injective`, and
  `Papers.arxiv_2602_17286.cliffordCongruencePair_toDiagSubsemigroup_injective`.
- `Papers.arxiv_2602_17286.natCard_con_strongSemilattice_le`,
  `Papers.arxiv_2602_17286.natCard_kernel_mul_diag_le_diag_strongSemilattice`,
  `Papers.arxiv_2602_17286.dscCoeff_strongSemilattice_bounds`: cardinality bounds and
  $0 < \chi(S) \le \chi(Y)$ for finite Clifford semigroups.
- `Papers.arxiv_2602_17286.cliffordToSemilatticeHom`,
  `Papers.arxiv_2602_17286.cliffordToSemilatticeHom_surjective`: canonical surjective projection
  from a Clifford semigroup onto its structure semilattice `InfSemigroup Y`.
- `Papers.arxiv_2602_17286.adjoinOneFiber`, `Papers.arxiv_2602_17286.adjoinOneBundle`,
  `Papers.arxiv_2602_17286.adjoinOneMulEquivWithOne`,
  `Papers.arxiv_2602_17286.adjoinOneDiagSubsemigroup`,
  `Papers.arxiv_2602_17286.adjoinOneDiagSubsemigroup_ne_toDiagSubsemigroup`,
  `Papers.arxiv_2602_17286.dscCoeff_adjoinOneBundle_lt`,
  `Papers.arxiv_2602_17286.exists_finite_clifford_dscCoeff_lt`: the $G^1$ Clifford semigroup
  realization, the non-$\rho_{N,\tau}$ diagonal subsemigroup for every proper subgroup $H < G$,
  and strictness of $\chi(S) \le \chi(Y)$.

## Source correspondence

- `Ratio.tex` (`arXiv:2602.17286`), Section 4:
  - Upper bound $|\mathrm{Cong}(S)| \le K |\mathrm{Cong}(Y)|$:
    `natCard_con_strongSemilattice_le`.
  - Diagonal subsemigroup pairs $(N, \tau)$ and $\rho_{N,\tau}$: `CliffordDiagPair`,
    `CliffordDiagPair.toDiagSubsemigroup`.
  - Lemma `\label{clifford diagonal subsemigroup family}`:
    `CliffordDiagPair.toDiagSubsemigroup`, `CliffordDiagPair.toDiagSubsemigroup_injective`,
    `cliffordCongruencePair_toDiagSubsemigroup_injective`.
  - Non-$\rho_{N,\tau}$ diagonal subsemigroup on $G^1$: `adjoinOneBundle`,
    `adjoinOneMulEquivWithOne`, `adjoinOneDiagSubsemigroup`,
    `adjoinOneDiagSubsemigroup_ne_toDiagSubsemigroup`.
  - Lower bound $K |\mathrm{Diag}(Y)| \le |\mathrm{Diag}(S)|$:
    `natCard_kernel_mul_diag_le_diag_strongSemilattice`.
  - Theorem `\label{Clifford Ratio Result}`: `dscCoeff_strongSemilattice_bounds`.
  - Strict inequality witness via $G^1$: `dscCoeff_adjoinOneBundle_lt`,
    `exists_finite_clifford_dscCoeff_lt`.
  - Canonical homomorphic image $S \twoheadrightarrow Y$: `cliffordToSemilatticeHom`,
    `cliffordToSemilatticeHom_surjective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17286

open Semigroup

/-! ### 1. Diagonal Subsemigroup Pairs on Clifford Semigroups -/

/-- A diagonal subsemigroup pair `(N, τ)` on a Clifford semigroup `StrongSemilattice B`:
a Clifford kernel `N` together with a diagonal subsemigroup `τ` on the structure semilattice
`InfSemigroup Y` (without the congruence-pair compatibility condition). -/
@[ext]
structure CliffordDiagPair {Y : Type*} [SemilatticeInf Y] {G : Y → Type*}
    [∀ α, Group (G α)] (B : StrongSemilatticeBundle Y G) where
  /-- The fiberwise normal kernel family. -/
  kernel : CliffordKernel B
  /-- The trace diagonal subsemigroup on `InfSemigroup Y`. -/
  trace : DiagSubsemigroup (InfSemigroup Y)

namespace CliffordDiagPair

section Basic

variable {Y : Type*} [SemilatticeInf Y] {G : Y → Type*} [∀ α, Group (G α)]

/-- Equivalence between `CliffordDiagPair B` and the product of kernels and trace diagonal
subsemigroups. -/
def equivProd (B : StrongSemilatticeBundle Y G) :
    CliffordDiagPair B ≃ CliffordKernel B × DiagSubsemigroup (InfSemigroup Y) where
  toFun p := (p.kernel, p.trace)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivProd_apply (B : StrongSemilatticeBundle Y G) (p : CliffordDiagPair B) :
    equivProd B p = (p.kernel, p.trace) := by rfl

@[simp]
theorem equivProd_symm_apply (B : StrongSemilatticeBundle Y G)
    (q : CliffordKernel B × DiagSubsemigroup (InfSemigroup Y)) :
    (equivProd B).symm q = ⟨q.1, q.2⟩ := by rfl

/-- Finiteness of `CliffordDiagPair B` when `Y` and all fibers `G α` are finite. -/
instance instFinite {B : StrongSemilatticeBundle Y G} [Finite Y] [∀ α, Finite (G α)] :
    Finite (CliffordDiagPair B) := by
  have : Finite (InfSemigroup Y) :=
    Finite.of_injective (fun y : InfSemigroup Y ↦ y.val) (fun _ _ h ↦ InfSemigroup.ext h)
  exact Finite.of_equiv _ (equivProd B).symm

/-- View a Clifford congruence pair as a diagonal subsemigroup pair. -/
def ofCongruencePair {B : StrongSemilatticeBundle Y G} (p : CliffordCongruencePair B) :
    CliffordDiagPair B where
  kernel := p.kernel
  trace := DiagSubsemigroup.ofCon p.trace

@[simp]
theorem ofCongruencePair_kernel {B : StrongSemilatticeBundle Y G} (p : CliffordCongruencePair B) :
    (ofCongruencePair p).kernel = p.kernel := by rfl

@[simp]
theorem ofCongruencePair_trace {B : StrongSemilatticeBundle Y G} (p : CliffordCongruencePair B) :
    (ofCongruencePair p).trace = DiagSubsemigroup.ofCon p.trace := by rfl

/-- The inclusion of congruence pairs into diagonal subsemigroup pairs is injective. -/
theorem ofCongruencePair_injective (B : StrongSemilatticeBundle Y G) :
    Function.Injective (ofCongruencePair (B := B)) := fun _ _ h ↦
  CliffordCongruencePair.ext (congrArg kernel h)
    (DiagSubsemigroup.ofCon_injective (congrArg trace h))

/-- The diagonal subsemigroup $\rho_{N,\tau}$ on `StrongSemilattice B` determined by a diagonal
subsemigroup pair `(N, τ)`. -/
def toDiagSubsemigroup {B : StrongSemilatticeBundle Y G} (p : CliffordDiagPair B) :
    DiagSubsemigroup (StrongSemilattice B) where
  r := CliffordRel B p.kernel p.trace
  refl' := (cliffordRel_refl ⟨fun a ↦ p.trace.refl a⟩).refl
  mul' := fun _ _ _ _ h₁ h₂ ↦ cliffordRel_mul (fun h1 h2 ↦ p.trace.mul h1 h2) h₁ h₂

@[simp]
theorem toDiagSubsemigroup_apply {B : StrongSemilatticeBundle Y G} (p : CliffordDiagPair B)
    (x y : StrongSemilattice B) :
    p.toDiagSubsemigroup x y ↔ CliffordRel B p.kernel p.trace x y := Iff.rfl

/-- For a congruence pair `p`, `toDiagSubsemigroup` agrees with the congruence `p.toCon`. -/
theorem toDiagSubsemigroup_ofCongruencePair {B : StrongSemilatticeBundle Y G}
    (p : CliffordCongruencePair B) :
    (ofCongruencePair p).toDiagSubsemigroup = DiagSubsemigroup.ofCon p.toCon := by
  ext x y
  simp only [toDiagSubsemigroup_apply, DiagSubsemigroup.ofCon_apply,
    CliffordCongruencePair.toCon_iff, cliffordRel_iff, ofCongruencePair_kernel,
    ofCongruencePair_trace]

/-- The map `(N, τ) ↦ ρ_{N, τ}` from diagonal subsemigroup pairs to diagonal subsemigroups on
`StrongSemilattice B` is injective. -/
theorem toDiagSubsemigroup_injective (B : StrongSemilatticeBundle Y G) :
    Function.Injective (toDiagSubsemigroup (B := B)) := by
  intro p q hpq
  have hrel : CliffordRel B p.kernel p.trace = CliffordRel B q.kernel q.trace := by
    funext x y
    have hxy : p.toDiagSubsemigroup x y = q.toDiagSubsemigroup x y :=
      congrFun (congrFun (congrArg DFunLike.coe hpq) x) y
    exact propext ((toDiagSubsemigroup_apply p x y).symm.trans
      ((iff_of_eq hxy).trans (toDiagSubsemigroup_apply q x y)))
  obtain ⟨hK, hτ⟩ := cliffordRel_inj ⟨fun a ↦ p.trace.refl a⟩ ⟨fun a ↦ q.trace.refl a⟩ hrel
  refine CliffordDiagPair.ext hK (DiagSubsemigroup.ext fun a b ↦ ?_)
  exact iff_of_eq (congrFun (congrFun hτ a) b)

end Basic

end CliffordDiagPair

/-- The map from congruence pairs to diagonal subsemigroups on `StrongSemilattice B` is
injective. -/
theorem cliffordCongruencePair_toDiagSubsemigroup_injective {Y : Type*} [SemilatticeInf Y]
    {G : Y → Type*} [∀ α, Group (G α)] (B : StrongSemilatticeBundle Y G) :
    Function.Injective (fun p : CliffordCongruencePair B ↦ DiagSubsemigroup.ofCon p.toCon) := by
  intro p q hpq
  apply CliffordDiagPair.ofCongruencePair_injective B
  apply CliffordDiagPair.toDiagSubsemigroup_injective B
  rw [CliffordDiagPair.toDiagSubsemigroup_ofCongruencePair,
    CliffordDiagPair.toDiagSubsemigroup_ofCongruencePair]
  exact hpq

/-! ### 2. Cardinality Bounds and the Clifford DSC Coefficient Inequality -/

section Bounds

variable {Y : Type*} [SemilatticeInf Y] {G : Y → Type*} [∀ α, Group (G α)]

omit [SemilatticeInf Y] in
private theorem finite_infSemigroup [Finite Y] : Finite (InfSemigroup Y) :=
  Finite.of_injective (fun y : InfSemigroup Y ↦ y.val) (fun _ _ h ↦ InfSemigroup.ext h)

private theorem finite_con_of_finite {S : Type*} [Mul S] [Finite S] : Finite (Con S) :=
  Finite.of_injective (fun c : Con S ↦ (c : S → S → Prop)) DFunLike.coe_injective

/-- Upper bound $|\mathrm{Cong}(S)| \le K |\mathrm{Cong}(Y)|$ for a finite Clifford semigroup
$S = \mathcal{S}[Y; G_\alpha; \phi_{\alpha,\beta}]$, where $K$ is the number of Clifford
kernels. -/
theorem natCard_con_strongSemilattice_le (B : StrongSemilatticeBundle Y G) [Finite Y]
    [∀ α, Finite (G α)] :
    Nat.card (Con (StrongSemilattice B)) ≤
      Nat.card (CliffordKernel B) * Nat.card (Con (InfSemigroup Y)) := by
  have : Finite (InfSemigroup Y) := finite_infSemigroup
  have : Finite (Con (InfSemigroup Y)) := finite_con_of_finite
  rw [Nat.card_congr (StrongSemilattice.conEquivCliffordCongruencePair B), ← Nat.card_prod]
  exact Nat.card_le_card_of_injective (fun p : CliffordCongruencePair B ↦ (p.kernel, p.trace))
    (CliffordCongruencePair.toProd_injective B)

/-- Lower bound $K |\mathrm{Diag}(Y)| \le |\mathrm{Diag}(S)|$ for a finite Clifford semigroup
$S = \mathcal{S}[Y; G_\alpha; \phi_{\alpha,\beta}]$. -/
theorem natCard_kernel_mul_diag_le_diag_strongSemilattice (B : StrongSemilatticeBundle Y G)
    [Finite Y] [∀ α, Finite (G α)] :
    Nat.card (CliffordKernel B) * Nat.card (DiagSubsemigroup (InfSemigroup Y)) ≤
      Nat.card (DiagSubsemigroup (StrongSemilattice B)) := by
  have : Finite (StrongSemilattice B) := StrongSemilattice.finite_of_finite B
  rw [← Nat.card_prod, ← Nat.card_congr (CliffordDiagPair.equivProd B)]
  exact Nat.card_le_card_of_injective CliffordDiagPair.toDiagSubsemigroup
    (CliffordDiagPair.toDiagSubsemigroup_injective B)

/-- For any finite Clifford semigroup $S = \mathcal{S}[Y; G_\alpha; \phi_{\alpha,\beta}]$,
its DSC coefficient satisfies $0 < \chi(S) \le \chi(Y)$. -/
theorem dscCoeff_strongSemilattice_bounds (B : StrongSemilatticeBundle Y G) [Finite Y]
    [∀ α, Finite (G α)] :
    0 < dscCoeff (StrongSemilattice B) ∧
      dscCoeff (StrongSemilattice B) ≤ dscCoeff (InfSemigroup Y) := by
  have : Finite (StrongSemilattice B) := StrongSemilattice.finite_of_finite B
  have : Finite (InfSemigroup Y) := finite_infSemigroup
  refine ⟨dscCoeff_pos (StrongSemilattice B), ?_⟩
  rw [dscCoeff_def, dscCoeff_def]
  have hK_pos : 0 < Nat.card (CliffordKernel B) := Nat.card_pos
  have hDS_pos : (0 : ℚ) < Nat.card (DiagSubsemigroup (StrongSemilattice B)) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hDY_pos : (0 : ℚ) < Nat.card (DiagSubsemigroup (InfSemigroup Y)) :=
    Nat.cast_pos.mpr Nat.card_pos
  rw [div_le_div_iff₀ hDS_pos hDY_pos]
  have hcon := natCard_con_strongSemilattice_le B
  have hdiag := natCard_kernel_mul_diag_le_diag_strongSemilattice B
  have hnat : Nat.card (Con (StrongSemilattice B)) *
      Nat.card (DiagSubsemigroup (InfSemigroup Y)) ≤
      Nat.card (Con (InfSemigroup Y)) *
      Nat.card (DiagSubsemigroup (StrongSemilattice B)) := by
    have hmul : Nat.card (CliffordKernel B) *
        (Nat.card (Con (StrongSemilattice B)) *
          Nat.card (DiagSubsemigroup (InfSemigroup Y))) ≤
        Nat.card (CliffordKernel B) *
        (Nat.card (Con (InfSemigroup Y)) *
          Nat.card (DiagSubsemigroup (StrongSemilattice B))) := by
      calc
        Nat.card (CliffordKernel B) *
            (Nat.card (Con (StrongSemilattice B)) *
              Nat.card (DiagSubsemigroup (InfSemigroup Y)))
          = Nat.card (Con (StrongSemilattice B)) *
              (Nat.card (CliffordKernel B) *
                Nat.card (DiagSubsemigroup (InfSemigroup Y))) := by ring
        _ ≤ (Nat.card (CliffordKernel B) * Nat.card (Con (InfSemigroup Y))) *
              Nat.card (DiagSubsemigroup (StrongSemilattice B)) :=
            Nat.mul_le_mul hcon hdiag
        _ = Nat.card (CliffordKernel B) *
              (Nat.card (Con (InfSemigroup Y)) *
                Nat.card (DiagSubsemigroup (StrongSemilattice B))) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hK_pos
  exact_mod_cast hnat

/-- Canonical semigroup homomorphism projecting a Clifford semigroup `StrongSemilattice B` onto
its structure semilattice `InfSemigroup Y`. -/
def cliffordToSemilatticeHom (B : StrongSemilatticeBundle Y G) :
    StrongSemilattice B →ₙ* InfSemigroup Y where
  toFun x := ⟨x.idx⟩
  map_mul' _ _ := rfl

@[simp]
theorem cliffordToSemilatticeHom_apply (B : StrongSemilatticeBundle Y G)
    (x : StrongSemilattice B) :
    cliffordToSemilatticeHom B x = ⟨x.idx⟩ := by rfl

/-- The structure semilattice `InfSemigroup Y` is a homomorphic image of `StrongSemilattice B`. -/
theorem cliffordToSemilatticeHom_surjective (B : StrongSemilatticeBundle Y G) :
    Function.Surjective (cliffordToSemilatticeHom B) :=
  fun ⟨α⟩ ↦ ⟨StrongSemilattice.idem B α, rfl⟩

end Bounds

/-! ### 3. Group With an Adjoined Identity $G^1$ and Strict Inequality -/

section AdjoinOne

/-- The two-fiber family over `Bool` realizing $G^1$: fiber `true` is the trivial group `PUnit`
(the adjoined identity `1`), and fiber `false` is `G`. -/
@[expose]
def adjoinOneFiber (G : Type*) : Bool → Type _
  | false => G
  | true => PUnit

/-- Fiberwise group structure on `adjoinOneFiber G`. -/
instance instGroupAdjoinOneFiber (G : Type*) [Group G] :
    ∀ α : Bool, Group (adjoinOneFiber G α)
  | false => inferInstanceAs (Group G)
  | true => inferInstanceAs (Group PUnit)

/-- Fiberwise finiteness on `adjoinOneFiber G` when `G` is finite. -/
instance instFiniteAdjoinOneFiber (G : Type*) [Finite G] :
    ∀ α : Bool, Finite (adjoinOneFiber G α)
  | false => inferInstanceAs (Finite G)
  | true => inferInstanceAs (Finite PUnit)

private def adjoinOneMap (G : Type*) [Group G] :
    ∀ ⦃α β : Bool⦄, β ≤ α → adjoinOneFiber G α →ₙ* adjoinOneFiber G β
  | false, false, _ => MulHom.id G
  | true, true, _ => MulHom.id PUnit
  | true, false, _ => ⟨fun _ ↦ (1 : G), fun _ _ ↦ (mul_one (1 : G)).symm⟩
  | false, true, h => False.elim (Bool.false_ne_true (le_antisymm (Bool.false_le true) h))

/-- The strong semilattice bundle over `Bool` realizing the Clifford semigroup $G^1$ (the group
`G` with a new external identity adjoined). -/
def adjoinOneBundle (G : Type*) [Group G] : StrongSemilatticeBundle Bool (adjoinOneFiber G) where
  map := adjoinOneMap G
  map_refl α _ := by cases α <;> rfl
  map_comp α β γ h₁ h₂ _ := by
    cases α <;> cases β <;> cases γ
    · rfl
    · exact False.elim (Bool.false_ne_true (le_antisymm (Bool.false_le true) h₂))
    · exact False.elim (Bool.false_ne_true (le_antisymm (Bool.false_le true) h₁))
    · exact False.elim (Bool.false_ne_true (le_antisymm (Bool.false_le true) h₁))
    · rfl
    · exact False.elim (Bool.false_ne_true (le_antisymm (Bool.false_le true) h₂))
    · rfl
    · rfl

/-- Canonical multiplicative isomorphism between `StrongSemilattice (adjoinOneBundle G)` and
`WithOne G`. -/
def adjoinOneMulEquivWithOne (G : Type*) [Group G] :
    StrongSemilattice (adjoinOneBundle G) ≃* WithOne G where
  toFun
    | ⟨true, _⟩ => (1 : WithOne G)
    | ⟨false, g⟩ => WithOne.coe g
  invFun
    | none => ⟨true, PUnit.unit⟩
    | some g => ⟨false, g⟩
  left_inv x := by
    rcases x with ⟨_ | _, a⟩
    · rfl
    · cases a; rfl
  right_inv x := by cases x <;> rfl
  map_mul' x y := by
    rcases x with ⟨_ | _, a⟩ <;> rcases y with ⟨_ | _, b⟩
    · rfl
    · exact congrArg WithOne.coe (mul_one a)
    · exact congrArg WithOne.coe (one_mul b)
    · rfl

private def adjoinOneRel {G : Type*} [Group G] (H : Subgroup G) :
    StrongSemilattice (adjoinOneBundle G) → StrongSemilattice (adjoinOneBundle G) → Prop
  | ⟨true, _⟩, ⟨true, _⟩ => True
  | ⟨false, _⟩, ⟨false, _⟩ => True
  | ⟨true, _⟩, ⟨false, b⟩ => b ∈ H
  | ⟨false, _⟩, ⟨true, _⟩ => False

/-- The diagonal subsemigroup $\{(1, 1)\} \cup (G \times G) \cup (\{1\} \times H)$ on $G^1$
associated to a subgroup `H ≤ G`. -/
def adjoinOneDiagSubsemigroup {G : Type*} [Group G] (H : Subgroup G) :
    DiagSubsemigroup (StrongSemilattice (adjoinOneBundle G)) where
  r := adjoinOneRel H
  refl' x := by rcases x with ⟨_ | _, a⟩ <;> trivial
  mul' w x y z h₁ h₂ := by
    rcases w with ⟨_ | _, w⟩ <;> rcases x with ⟨_ | _, x⟩ <;>
      rcases y with ⟨_ | _, y⟩ <;> rcases z with ⟨_ | _, z⟩
    · trivial
    · exact False.elim h₂
    · trivial
    · trivial
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₁
    · trivial
    · exact False.elim h₂
    · exact H.mul_mem h₁ h₂
    · change (x : G) * 1 ∈ H
      rw [mul_one]
      exact h₁
    · trivial
    · exact False.elim h₂
    · change (1 : adjoinOneFiber G false) * z ∈ H
      rw [one_mul]
      exact h₂
    · trivial

@[simp]
theorem adjoinOneDiagSubsemigroup_true_true {G : Type*} [Group G] (H : Subgroup G)
    (a b : adjoinOneFiber G true) :
    adjoinOneDiagSubsemigroup H ⟨true, a⟩ ⟨true, b⟩ := trivial

@[simp]
theorem adjoinOneDiagSubsemigroup_false_false {G : Type*} [Group G] (H : Subgroup G)
    (a b : G) :
    adjoinOneDiagSubsemigroup H ⟨false, a⟩ ⟨false, b⟩ := trivial

@[simp]
theorem adjoinOneDiagSubsemigroup_true_false_iff {G : Type*} [Group G] (H : Subgroup G)
    (a : adjoinOneFiber G true) (b : G) :
    adjoinOneDiagSubsemigroup H ⟨true, a⟩ ⟨false, b⟩ ↔ b ∈ H := Iff.rfl

@[simp]
theorem not_adjoinOneDiagSubsemigroup_false_true {G : Type*} [Group G] (H : Subgroup G)
    (a : G) (b : adjoinOneFiber G true) :
    ¬ adjoinOneDiagSubsemigroup H ⟨false, a⟩ ⟨true, b⟩ := not_false

/-- For every proper subgroup `H < G`, the diagonal subsemigroup
$\{(1, 1)\} \cup (G \times G) \cup (\{1\} \times H)$ on $G^1$ is not of the form $\rho_{N,\tau}$
for any diagonal subsemigroup pair `(N, τ)`. -/
theorem adjoinOneDiagSubsemigroup_ne_toDiagSubsemigroup {G : Type*} [Group G] {H : Subgroup G}
    (hH : H ≠ ⊤) (p : CliffordDiagPair (adjoinOneBundle G)) :
    adjoinOneDiagSubsemigroup H ≠ p.toDiagSubsemigroup := by
  intro heq
  have hiff : ∀ x y : StrongSemilattice (adjoinOneBundle G),
      adjoinOneDiagSubsemigroup H x y ↔
        CliffordRel (adjoinOneBundle G) p.kernel p.trace x y := fun x y ↦ by
    rw [heq, CliffordDiagPair.toDiagSubsemigroup_apply]
  have htr : p.trace ⟨true⟩ ⟨false⟩ := by
    have h1 : adjoinOneDiagSubsemigroup H ⟨true, PUnit.unit⟩ ⟨false, (1 : G)⟩ := H.one_mem
    exact (cliffordRel_iff.mp ((hiff _ _).mp h1)).1
  have hker : ∀ g : G, g ∈ p.kernel.sub false := fun g ↦ by
    have hfg : CliffordRel (adjoinOneBundle G) p.kernel p.trace
        ⟨false, g⟩ (StrongSemilattice.idem (adjoinOneBundle G) false) :=
      (hiff _ _).mp trivial
    exact (cliffordRel_mk_idem_iff (B := adjoinOneBundle G)
      ⟨fun a ↦ p.trace.refl a⟩ false g).mp hfg
  have hex : ∃ g : G, g ∉ H := by
    by_contra hall
    push Not at hall
    exact hH (eq_top_iff.mpr fun g _ ↦ hall g)
  obtain ⟨g, hg⟩ := hex
  have hrel : CliffordRel (adjoinOneBundle G) p.kernel p.trace
      ⟨true, PUnit.unit⟩ ⟨false, g⟩ :=
    cliffordRel_iff.mpr ⟨htr, hker _⟩
  exact hg ((hiff ⟨true, PUnit.unit⟩ ⟨false, g⟩).mpr hrel)

/-- For any finite nontrivial group `G`, the Clifford semigroup $G^1$ satisfies the strict
inequality $\chi(G^1) < \chi(Y)$ (where $Y = \mathrm{Bool}$). -/
theorem dscCoeff_adjoinOneBundle_lt (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    dscCoeff (StrongSemilattice (adjoinOneBundle G)) < dscCoeff (InfSemigroup Bool) := by
  set B := adjoinOneBundle G
  have : Finite (StrongSemilattice B) := StrongSemilattice.finite_of_finite B
  have : Finite (InfSemigroup Bool) := finite_infSemigroup
  let _ : Fintype (CliffordDiagPair B) := Fintype.ofFinite _
  let _ : Fintype (DiagSubsemigroup (StrongSemilattice B)) := Fintype.ofFinite _
  have hbot_ne_top : (⊥ : Subgroup G) ≠ ⊤ := by
    intro h
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hmem : g ∈ (⊥ : Subgroup G) := h ▸ Subgroup.mem_top g
    exact hg (Subgroup.mem_bot.mp hmem)
  have hnot_surj : ¬ Function.Surjective (CliffordDiagPair.toDiagSubsemigroup (B := B)) := by
    intro hsurj
    obtain ⟨p, hp⟩ := hsurj (adjoinOneDiagSubsemigroup (⊥ : Subgroup G))
    exact adjoinOneDiagSubsemigroup_ne_toDiagSubsemigroup hbot_ne_top p hp.symm
  have hcard_lt : Nat.card (CliffordKernel B) * Nat.card (DiagSubsemigroup (InfSemigroup Bool)) <
      Nat.card (DiagSubsemigroup (StrongSemilattice B)) := by
    rw [← Nat.card_prod, ← Nat.card_congr (CliffordDiagPair.equivProd B)]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hle := Fintype.card_le_of_injective CliffordDiagPair.toDiagSubsemigroup
      (CliffordDiagPair.toDiagSubsemigroup_injective B)
    refine lt_of_le_of_ne hle fun heq ↦ hnot_surj ?_
    exact ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨CliffordDiagPair.toDiagSubsemigroup_injective B, heq⟩).2
  have hcon := natCard_con_strongSemilattice_le B
  have hCS_pos : 0 < Nat.card (Con (StrongSemilattice B)) := by
    have : Finite (Con (StrongSemilattice B)) := finite_con_of_finite
    have : Nonempty (Con (StrongSemilattice B)) := ⟨⊥⟩
    exact Nat.card_pos
  have hDS_pos : (0 : ℚ) < Nat.card (DiagSubsemigroup (StrongSemilattice B)) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hDY_pos : (0 : ℚ) < Nat.card (DiagSubsemigroup (InfSemigroup Bool)) :=
    Nat.cast_pos.mpr Nat.card_pos
  rw [dscCoeff_def, dscCoeff_def, div_lt_div_iff₀ hDS_pos hDY_pos]
  have hnat : Nat.card (Con (StrongSemilattice B)) *
      Nat.card (DiagSubsemigroup (InfSemigroup Bool)) <
      Nat.card (Con (InfSemigroup Bool)) *
      Nat.card (DiagSubsemigroup (StrongSemilattice B)) := by
    have hmul : Nat.card (CliffordKernel B) *
        (Nat.card (Con (StrongSemilattice B)) *
          Nat.card (DiagSubsemigroup (InfSemigroup Bool))) <
        Nat.card (CliffordKernel B) *
        (Nat.card (Con (InfSemigroup Bool)) *
          Nat.card (DiagSubsemigroup (StrongSemilattice B))) := by
      calc
        Nat.card (CliffordKernel B) *
            (Nat.card (Con (StrongSemilattice B)) *
              Nat.card (DiagSubsemigroup (InfSemigroup Bool)))
          = Nat.card (Con (StrongSemilattice B)) *
              (Nat.card (CliffordKernel B) *
                Nat.card (DiagSubsemigroup (InfSemigroup Bool))) := by ring
        _ < Nat.card (Con (StrongSemilattice B)) *
              Nat.card (DiagSubsemigroup (StrongSemilattice B)) :=
            Nat.mul_lt_mul_of_pos_left hcard_lt hCS_pos
        _ ≤ (Nat.card (CliffordKernel B) * Nat.card (Con (InfSemigroup Bool))) *
              Nat.card (DiagSubsemigroup (StrongSemilattice B)) :=
            Nat.mul_le_mul_right _ hcon
        _ = Nat.card (CliffordKernel B) *
              (Nat.card (Con (InfSemigroup Bool)) *
                Nat.card (DiagSubsemigroup (StrongSemilattice B))) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact_mod_cast hnat

/-- Unconditional witness that the inequality $\chi(S) \le \chi(Y)$ for finite Clifford
semigroups can be strict, realized by $(\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}))^1$. -/
theorem exists_finite_clifford_dscCoeff_lt :
    ∃ (Y : Type) (_ : SemilatticeInf Y) (_ : Finite Y) (G : Y → Type)
      (_ : ∀ α, Group (G α)) (_ : ∀ α, Finite (G α)) (B : StrongSemilatticeBundle Y G),
      dscCoeff (StrongSemilattice B) < dscCoeff (InfSemigroup Y) := by
  have : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  exact ⟨Bool, inferInstance, inferInstance, adjoinOneFiber (Multiplicative (ZMod 2)),
    inferInstance, inferInstance, adjoinOneBundle (Multiplicative (ZMod 2)),
    dscCoeff_adjoinOneBundle_lt (Multiplicative (ZMod 2))⟩

end AdjoinOne

end Papers.arxiv_2602_17286
