module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, Kerou Wen, "On the
   automorphisms of the power semigroups of a numerical semigroup", arXiv:2604.26901,
   https://arxiv.org/abs/2604.26901, DOI: https://doi.org/10.1112/tlm3.70030. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Automorphism
public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.FinitaryRestriction
public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.SingletonRigidity
public import Papers.arxiv_2604_26901.FinitaryPairRigidity
public import Papers.arxiv_2604_26901.NumericalSemigroup

import Mathlib.SetTheory.Cardinal.Basic

/-!
# Main Results of Tringali--Wen (`arXiv:2604.26901`)

This module formalizes all main theorems, propositions, lemmas, claims, and future-research
corollaries of Salvatore Tringali and Kerou Wen, *On the automorphisms of the power semigroups of
a numerical semigroup* (`arXiv:2604.26901`, *Trans. London Math. Soc.* 13 (2026), e70030):

- **Section 2**: finiteness of solutions to $X A = B$, exponential and linear lower bounds on
  solution counts for $X A = A^n$ and $A^{2n} = A^n X$, finitary restriction of isomorphisms
  $\mathcal{P}_1(H) \simeq^* \mathcal{P}_1(K)$ and $\mathcal{P}(H) \simeq^* \mathcal{P}(K)$,
  and the equalizing principle for idempotents.
- **Section 3**: triviality of $\mathrm{Aut}(\mathcal{P}_0(H))$ for every numerical monoid $H$
  (`subsingleton_addAut_reducedAddPowerMonoid`, Theorem `\ref{thm:aut(P_0(H))}`).
- **Section 4**: singleton rigidity and minimum preservation for automorphisms of $\mathcal{P}(H)$
  ($H$ a numerical semigroup), the $T$-conjugacy quotient isomorphism
  $\mathcal{P}(H)/{\sim_T} \simeq^+ \mathcal{P}_0(\mathbb{N})$ (Claim A), the induced quotient
  automorphism $r_f$ (Claim B), and triviality of $\mathrm{Aut}(\mathcal{P}(H))$ for every
  numerical semigroup $H$ (`subsingleton_addAut_addPowerSemigroup`,
  Theorem `\ref{thm:aut(P(S))-is-trivial}`).
- **Section 5**: canonical isomorphism corollaries, Tringali--Wen Conjectures A and B, and
  concrete instantiations on $\langle 2, 3 \rangle$ and $\{2\} \cup \mathbb{N}_{\ge 4}$.

## Main declarations

- `Papers.arxiv_2604_26901.reducedAddPowerMonoid_addAut_apply_eq_self`,
  `Papers.arxiv_2604_26901.subsingleton_addAut_reducedAddPowerMonoid`
  (Theorem `\ref{thm:aut(P_0(H))}`).
- `Papers.arxiv_2604_26901.addPowerSemigroup_addAut_singleton_eq_self`
  (Lemma `\ref{lem:two-element-sets-are-fixed}`).
- `Papers.arxiv_2604_26901.sInf_coe_addAut_apply` (Lemma `\ref{lem:minima-are-preserved}`).
- `Papers.arxiv_2604_26901.tConjugacyQuotientAddEquivReducedNat`
  (Claim A, `\ref{thm:aut(P(S))-is-trivial:claim_A}`).
- `Papers.arxiv_2604_26901.tConjugacyQuotientAddAut`
  (Claim B, `\ref{thm:aut(P(S))-is-trivial:claim_B}`).
- `Papers.arxiv_2604_26901.addPowerSemigroup_addAut_apply_eq_self`,
  `Papers.arxiv_2604_26901.subsingleton_addAut_addPowerSemigroup`
  (Theorem `\ref{thm:aut(P(S))-is-trivial}`).

## Source correspondence

- Source paper: `sect_02.tex`, `sect_03.tex`, `sect_04.tex`,
  `sect_05.tex` (`arXiv:2604.26901`)
  - `\label{lem:AX=B_has_finitely_many_solutions}`: `finite_setOf_mul_eq_of_rightRegular`.
  - `\label{XA=A^n}`: `two_pow_mk_sdiff_one_le_mk_mul_eq_pow`.
  - `\label{thm:restriction-from-P1-to-Pfin1}`: `restrictFinMulEquiv`, `restrictFinAddEquiv`.
  - `\label{at-least-|A|-solutions}`: `mk_le_mk_pow_two_mul_eq`.
  - `\label{thm:restriction-from-P-to-Pfin}`: `restrictFinMulEquiv_comm_cancel`,
    `restrictFinAddEquiv_comm_cancel`.
  - `\label{rem:algebraic-characterization-of-membership-for-idemps-containing-identity}`:
    `mem_iff_pair_mul_eq_and_mul_pair_eq`.
  - `\label{prop:equalizing-principle}`: `equalizing_principle`, `add_equalizing_principle`.
  - `\label{thm:aut(P_0(H))}`: `reducedAddPowerMonoid_addAut_apply_eq_self`,
    `subsingleton_addAut_reducedAddPowerMonoid`.
  - `\label{lem:two-element-sets-are-fixed}`: `addPowerSemigroup_addAut_singleton_eq_self`.
  - `\label{lem:minima-are-preserved}`: `sInf_coe_addAut_apply`.
  - `\label{thm:aut(P(S))-is-trivial:claim_A}`: `tConjugacyQuotientAddEquivReducedNat`.
  - `\label{thm:aut(P(S))-is-trivial:claim_B}`: `tConjugacyQuotientAddAut`.
  - `\label{thm:aut(P(S))-is-trivial}`: `addPowerSemigroup_addAut_apply_eq_self`,
    `subsingleton_addAut_addPowerSemigroup`.
  - `\label{conj:A}`, `\label{conj:B}`: `conjectureA_implies_natCard_eq_two`,
    `conjectureB_implies_restrict_reduced_and_fin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_26901

open scoped Cardinal Pointwise

section Section2Preliminaries

/-- **Lemma 2.1 of `arXiv:2604.26901`**:
if $A$ and $B$ are non-empty subsets of a semigroup $H$, $A$ contains a right-cancellative
element, and $B$ is finite, then $\{X \in \mathcal{P}(H) \mid X A = B\}$ is finite. -/
theorem finite_setOf_mul_eq_of_rightRegular {H : Type*} [Semigroup H] {A B : PowerSemigroup H}
    (hB : (B : Set H).Finite) (ha : ∃ a ∈ A, IsRightRegular a) :
    {X : PowerSemigroup H | X * A = B}.Finite :=
  PowerSemigroup.finite_setOf_mul_eq hB ha

/-- **Lemma 2.2 of `arXiv:2604.26901`** (`\label{XA=A^n}`, cardinal form): for any monoid $H$,
any $A \in \mathcal{P}_1(H)$, and any $n > 2$, the equation $X A = A^n$ has at least
$2^{|A \setminus \{1_H\}|}$ solutions over $\mathcal{P}_1(H)$. -/
theorem two_pow_mk_sdiff_one_le_mk_mul_eq_pow {H : Type*} [Monoid H]
    (A : ReducedPowerMonoid H) {n : ℕ} (hn : 2 < n) :
    (2 : Cardinal) ^ #↥((A : Set H) \ {1}) ≤
      #{X : ReducedPowerMonoid H // X * A = A ^ n} := by
  obtain ⟨f, hf⟩ := ReducedPowerMonoid.exists_injective_set_compl_one_to_mul_eq_pow A hn
  rw [← Cardinal.mk_set]
  exact Cardinal.mk_le_of_injective hf

/-- **Theorem 2.3 of `arXiv:2604.26901`**, generalized
to arbitrary monoids $H$ and $K$: every isomorphism $f : \mathcal{P}_1(H) \simeq^*
\mathcal{P}_1(K)$ maps $\mathcal{P}_{\mathrm{fin},1}(H)$ bijectively onto
$\mathcal{P}_{\mathrm{fin},1}(K)$ and restricts to an isomorphism
$\mathcal{P}_{\mathrm{fin},1}(H) \simeq^* \mathcal{P}_{\mathrm{fin},1}(K)$. -/
def restrictFinMulEquiv {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedPowerMonoid H ≃* ReducedPowerMonoid K) :
    ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K :=
  ReducedPowerMonoid.restrictFinMulEquiv f

/-- Additive counterpart of `restrictFinMulEquiv`,
generalized to arbitrary additive monoids. -/
def restrictFinAddEquiv {H K : Type*} [AddMonoid H] [AddMonoid K]
    (f : ReducedAddPowerMonoid H ≃+ ReducedAddPowerMonoid K) :
    ReducedFinAddPowerMonoid H ≃+ ReducedFinAddPowerMonoid K :=
  ReducedAddPowerMonoid.restrictFinAddEquiv f

/-- **Lemma 2.4 of `arXiv:2604.26901`** (`\label{at-least-|A|-solutions}`, cardinal form):
for a cancellative commutative semigroup $H$, $A \in \mathcal{P}(H)$, and $n > 1$, the equation
$A^{2n} = A^n X$ has at least $|A|$ solutions over $\mathcal{P}(H)$. -/
theorem mk_le_mk_pow_two_mul_eq {H : Type*} [CommSemigroup H] [IsCancelMul H]
    (A : PowerSemigroup H) {n : ℕ+} (hn : 1 < n) :
    #↥(A : Set H) ≤ #{X : PowerSemigroup H // A ^ (2 * n) = A ^ n * X} := by
  obtain ⟨x₁, hx₁, f, hf⟩ := PowerSemigroup.exists_injective_option_to_pow_two_mul_eq A hn
  have hopt : #↥(A : Set H) = #(Option ↥((A : Set H) \ {x₁})) := by
    classical
    have heq : Option ↥((A : Set H) \ {x₁}) ≃ ↥(A : Set H) :=
      { toFun := fun
          | Option.none => ⟨x₁, hx₁⟩
          | Option.some x => ⟨x.1, x.2.1⟩
        invFun := fun x ↦ if hx : x.1 = x₁ then Option.none else Option.some ⟨x.1, ⟨x.2, hx⟩⟩
        left_inv := fun
          | Option.none => by simp
          | Option.some x => by
            have hne : x.1 ≠ x₁ := x.2.2
            simp [hne]
        right_inv := fun x ↦ by
          by_cases hx : x.1 = x₁
          · simp only [hx, ↓reduceDIte]
            exact Subtype.ext hx.symm
          · simp [hx] }
    exact (Cardinal.mk_congr heq).symm
  rw [hopt]
  exact Cardinal.mk_le_of_injective hf

/-- **Theorem 2.5 of `arXiv:2604.26901`**:
for cancellative commutative semigroups $H$ and $K$, every isomorphism
$f : \mathcal{P}(H) \simeq^* \mathcal{P}(K)$ restricts to
$\mathcal{P}_{\mathrm{fin}}(H) \simeq^* \mathcal{P}_{\mathrm{fin}}(K)$. -/
def restrictFinMulEquiv_comm_cancel {H K : Type*} [CommSemigroup H] [IsCancelMul H]
    [CommSemigroup K] [IsCancelMul K] (f : PowerSemigroup H ≃* PowerSemigroup K) :
    FinPowerSemigroup H ≃* FinPowerSemigroup K :=
  PowerSemigroup.restrictFinMulEquiv f

/-- Additive counterpart of `restrictFinMulEquiv_comm_cancel`. -/
def restrictFinAddEquiv_comm_cancel {H K : Type*} [AddCommSemigroup H] [IsCancelAdd H]
    [AddCommSemigroup K] [IsCancelAdd K] (f : AddPowerSemigroup H ≃+ AddPowerSemigroup K) :
    FinAddPowerSemigroup H ≃+ FinAddPowerSemigroup K :=
  AddPowerSemigroup.restrictFinAddEquiv f

/-- **Remark 2.6 of `arXiv:2604.26901`**:
for a monoid $H$ and an idempotent $E \in \mathcal{P}_1(H)$, $y \in E \iff \{1_H, y\} E = E \iff
E \{1_H, y\} = E$. -/
theorem mem_iff_pair_mul_eq_and_mul_pair_eq {H : Type*} [Monoid H] {E : ReducedPowerMonoid H}
    (hE : IsIdempotentElem E) (y : H) :
    (y ∈ E ↔ ReducedPowerMonoid.pair y * E = E) ∧
      (y ∈ E ↔ E * ReducedPowerMonoid.pair y = E) :=
  ⟨ReducedPowerMonoid.mem_iff_pair_mul_eq hE y, ReducedPowerMonoid.mem_iff_mul_pair_eq hE y⟩

/-- **Proposition 2.7 of `arXiv:2604.26901`**:
if $\mathcal{D} \le \mathcal{P}(H)$ is a submonoid containing $\{1_H, x\}$ for all $x \in H$ and
every idempotent of $\mathcal{D}$ contains $1_H$, then any automorphism $f$ of $\mathcal{D}$ fixing
each $\{1_H, x\}$ fixes every idempotent of $\mathcal{D}$. -/
theorem equalizing_principle {H : Type*} [Monoid H]
    (𝒟 : Submonoid (PowerSemigroup H))
    (hpair : ∀ x : H, (⟨{1, x}, Set.insert_nonempty 1 {x}⟩ : PowerSemigroup H) ∈ 𝒟)
    (hone : ∀ E : 𝒟, IsIdempotentElem E → (1 : H) ∈ (E.1 : Set H))
    (f : MulAut 𝒟)
    (hf : ∀ x : H,
      f ⟨⟨{1, x}, Set.insert_nonempty 1 {x}⟩, hpair x⟩ =
        ⟨⟨{1, x}, Set.insert_nonempty 1 {x}⟩, hpair x⟩)
    {E : 𝒟} (hE : IsIdempotentElem E) :
    f E = E :=
  PowerSemigroup.eq_of_isIdempotentElem_of_mulAut_pair_eq 𝒟 hpair hone f hf hE

/-- Additive counterpart of `equalizing_principle`. -/
theorem add_equalizing_principle {H : Type*} [AddMonoid H]
    (𝒟 : AddSubmonoid (AddPowerSemigroup H))
    (hpair : ∀ x : H, (⟨{0, x}, Set.insert_nonempty 0 {x}⟩ : AddPowerSemigroup H) ∈ 𝒟)
    (hzero : ∀ E : 𝒟, IsAddIdempotentElem E → (0 : H) ∈ (E.1 : Set H))
    (f : AddAut 𝒟)
    (hf : ∀ x : H,
      f ⟨⟨{0, x}, Set.insert_nonempty 0 {x}⟩, hpair x⟩ =
        ⟨⟨{0, x}, Set.insert_nonempty 0 {x}⟩, hpair x⟩)
    {E : 𝒟} (hE : IsAddIdempotentElem E) :
    f E = E := by
  have hfE : IsAddIdempotentElem (f E) := hE.map f
  let E₀ : ReducedAddPowerMonoid H := ⟨(E.1 : Set H), hzero E hE⟩
  let fE₀ : ReducedAddPowerMonoid H := ⟨((f E).1 : Set H), hzero (f E) hfE⟩
  have hE₀ : IsAddIdempotentElem E₀ :=
    SetLike.coe_injective (congrArg (fun X : 𝒟 ↦ (X.1 : Set H)) hE)
  have hfE₀ : IsAddIdempotentElem fE₀ :=
    SetLike.coe_injective (congrArg (fun X : 𝒟 ↦ (X.1 : Set H)) hfE)
  apply Subtype.ext; ext y
  let Py : 𝒟 := ⟨⟨{0, y}, Set.insert_nonempty 0 {y}⟩, hpair y⟩
  have hPyE : Py + E = E ↔ ReducedAddPowerMonoid.pair y + E₀ = E₀ :=
    ⟨fun h ↦ SetLike.coe_injective (congrArg (fun X : 𝒟 ↦ (X.1 : Set H)) h),
     fun h ↦ Subtype.ext (SetLike.coe_injective
       (congrArg (SetLike.coe : ReducedAddPowerMonoid H → Set H) h))⟩
  have hPyfE : Py + f E = f E ↔ ReducedAddPowerMonoid.pair y + fE₀ = fE₀ :=
    ⟨fun h ↦ SetLike.coe_injective (congrArg (fun X : 𝒟 ↦ (X.1 : Set H)) h),
     fun h ↦ Subtype.ext (SetLike.coe_injective
       (congrArg (SetLike.coe : ReducedAddPowerMonoid H → Set H) h))⟩
  calc
    y ∈ (f E).1 ↔ ReducedAddPowerMonoid.pair y + fE₀ = fE₀ :=
      ReducedAddPowerMonoid.mem_iff_pair_add_eq hfE₀ y
    _ ↔ Py + f E = f E := hPyfE.symm
    _ ↔ f (Py + E) = f E := by rw [map_add, hf y]
    _ ↔ Py + E = E := f.injective.eq_iff
    _ ↔ ReducedAddPowerMonoid.pair y + E₀ = E₀ := hPyE
    _ ↔ y ∈ E.1 := (ReducedAddPowerMonoid.mem_iff_pair_add_eq hE₀ y).symm

end Section2Preliminaries

section Section3ReducedPowerMonoid

/-- **Theorem 3.3 of `arXiv:2604.26901`** (`\label{thm:aut(P_0(H))}`, pointwise form):
for every numerical monoid $H$, every additive automorphism $f$ of $\mathcal{P}_0(H)$ fixes
every element $X \in \mathcal{P}_0(H)$. -/
theorem reducedAddPowerMonoid_addAut_apply_eq_self {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) (f : AddAut (ReducedAddPowerMonoid H))
    (X : ReducedAddPowerMonoid H) :
    f X = X := by
  ext y
  by_cases hy0 : y = 0
  · subst hy0
    exact ⟨fun _ ↦ X.zero_mem, fun _ ↦ (f X).zero_mem⟩
  · have htail_idem : IsAddIdempotentElem
        (ReducedAddPowerMonoid.ofAddSubmonoid (tailSubmonoid H y)) :=
      ReducedAddPowerMonoid.isAddIdempotentElem_ofAddSubmonoid (tailSubmonoid H y)
    have hpunct_idem : IsAddIdempotentElem
        (ReducedAddPowerMonoid.ofAddSubmonoid (puncturedTailSubmonoid H y hy0)) :=
      ReducedAddPowerMonoid.isAddIdempotentElem_ofAddSubmonoid (puncturedTailSubmonoid H y hy0)
    have hfix_idem (E : ReducedAddPowerMonoid H) (hE : IsAddIdempotentElem E) : f E = E := by
      have hpair_fix (x : H) :
          ReducedAddPowerMonoid.pair x + f E = f E ↔
            ReducedAddPowerMonoid.pair x + E = E := by
        nth_rw 1 [← reducedAddPowerMonoid_addAut_pair_eq_self hH f x]
        rw [← map_add, f.injective.eq_iff]
      ext z
      rw [ReducedAddPowerMonoid.mem_iff_pair_add_eq (hE.map f) z, hpair_fix z,
        ← ReducedAddPowerMonoid.mem_iff_pair_add_eq hE z]
    have hfix_tail :
        f (ReducedAddPowerMonoid.ofAddSubmonoid (tailSubmonoid H y)) =
          ReducedAddPowerMonoid.ofAddSubmonoid (tailSubmonoid H y) :=
      hfix_idem _ htail_idem
    have hfix_punct :
        f (ReducedAddPowerMonoid.ofAddSubmonoid (puncturedTailSubmonoid H y hy0)) =
          ReducedAddPowerMonoid.ofAddSubmonoid (puncturedTailSubmonoid H y hy0) :=
      hfix_idem _ hpunct_idem
    rw [mem_iff_tailSubmonoid_add_eq (f X) hy0, ← hfix_tail, ← hfix_punct, ← map_add, ← map_add,
      f.injective.eq_iff, ← mem_iff_tailSubmonoid_add_eq X hy0]

/-- **Theorem 3.3 of `arXiv:2604.26901`**:
$\mathrm{Aut}(\mathcal{P}_0(H))$ is trivial for every numerical monoid $H$. -/
theorem subsingleton_addAut_reducedAddPowerMonoid {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) :
    Subsingleton (AddAut (ReducedAddPowerMonoid H)) :=
  ⟨fun f g ↦ AddEquiv.ext fun X ↦
    (reducedAddPowerMonoid_addAut_apply_eq_self hH f X).trans
      (reducedAddPowerMonoid_addAut_apply_eq_self hH g X).symm⟩

end Section3ReducedPowerMonoid

section Section4LargePowerSemigroup

/-- **Lemma 4.1 of `arXiv:2604.26901`**:
if $H$ is a numerical semigroup and $f$ is an additive automorphism of $\mathcal{P}(H)$, then
the singleton $\{x\}$ is a fixed point of $f$ for each $x \in H$. -/
theorem addPowerSemigroup_addAut_singleton_eq_self {H : AddSubsemigroup ℕ}
    (hH : IsNumericalSemigroup H) (f : AddAut (AddPowerSemigroup H)) (x : H) :
    f (AddPowerSemigroup.singleton x) = AddPowerSemigroup.singleton x := by
  obtain ⟨g, hg⟩ := AddPowerSemigroup.exists_addEquiv_singleton_apply_eq f
  rw [hg x, isNumericalSemigroup_addAut_apply hH g x]

/-- Minimum element of a nonempty subset $X \subseteq H \subseteq \mathbb{N}$ viewed as a natural
number. -/
noncomputable def setMinNat {H : AddSubsemigroup ℕ} (X : AddPowerSemigroup H) : ℕ :=
  sInf (Subtype.val '' (X : Set H))

lemma setMinNat_mem {H : AddSubsemigroup ℕ} (X : AddPowerSemigroup H) :
    setMinNat X ∈ Subtype.val '' (X : Set H) :=
  Nat.sInf_mem (X.coe_nonempty.image Subtype.val)

lemma setMinNat_mem_subsemigroup {H : AddSubsemigroup ℕ} (X : AddPowerSemigroup H) :
    setMinNat X ∈ H := by
  obtain ⟨x, _, hxeq⟩ := setMinNat_mem X
  exact hxeq ▸ x.2

lemma setMinNat_le {H : AddSubsemigroup ℕ} {X : AddPowerSemigroup H} {x : H}
    (hx : x ∈ X) : setMinNat X ≤ (x : ℕ) :=
  Nat.sInf_le ⟨x, hx, rfl⟩

lemma setMinNat_singleton {H : AddSubsemigroup ℕ} (x : H) :
    setMinNat (AddPowerSemigroup.singleton x) = (x : ℕ) := by
  simp only [setMinNat, AddPowerSemigroup.coe_singleton, Set.image_singleton, csInf_singleton]

lemma setMinNat_add {H : AddSubsemigroup ℕ} (X Y : AddPowerSemigroup H) :
    setMinNat (X + Y) = setMinNat X + setMinNat Y := by
  apply le_antisymm
  · obtain ⟨x₀, hx₀, hx₀_eq⟩ := setMinNat_mem X
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := setMinNat_mem Y
    have hmem : x₀ + y₀ ∈ X + Y :=
      AddPowerSemigroup.mem_add.mpr ⟨x₀, hx₀, y₀, hy₀, rfl⟩
    have hle := setMinNat_le hmem
    change setMinNat (X + Y) ≤ (x₀ : ℕ) + (y₀ : ℕ) at hle
    omega
  · obtain ⟨z₀, hz₀, hz₀_eq⟩ := setMinNat_mem (X + Y)
    obtain ⟨x, hx, y, hy, rfl⟩ := AddPowerSemigroup.mem_add.mp hz₀
    have hx_le := setMinNat_le hx
    have hy_le := setMinNat_le hy
    rw [← hz₀_eq]
    change setMinNat X + setMinNat Y ≤ (x : ℕ) + (y : ℕ)
    omega

/-- **Lemma 4.2 of `arXiv:2604.26901`**:
if $H$ is a numerical semigroup and $f$ is an additive automorphism of $\mathcal{P}(H)$, then
$\min f(X) = \min X$ for every $X \in \mathcal{P}(H)$. -/
theorem sInf_coe_addAut_apply {H : AddSubsemigroup ℕ}
    (hH : IsNumericalSemigroup H) (f : AddAut (AddPowerSemigroup H))
    (X : AddPowerSemigroup H) :
    sInf (Subtype.val '' (f X : Set H)) = sInf (Subtype.val '' (X : Set H)) := by
  change setMinNat (f X) = setMinNat X
  let k := numericalConductor H
  let Zk : AddPowerSemigroup H :=
    ⟨{x : H | k ≤ (x : ℕ)}, ⟨⟨k, mem_of_numericalConductor_le hH le_rfl⟩, show k ≤ k from le_rfl⟩⟩
  obtain ⟨m, hmX, hmeq⟩ := setMinNat_mem X
  have hZk_eq : Zk + X = Zk + AddPowerSemigroup.singleton m := by
    ext x
    simp only [AddPowerSemigroup.mem_add, AddPowerSemigroup.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, y, hy, rfl⟩
      have hle_m : (m : ℕ) ≤ (y : ℕ) := hmeq ▸ setMinNat_le hy
      have hzk : k ≤ (z : ℕ) := hz
      have hmemH : (z : ℕ) + (y : ℕ) - (m : ℕ) ∈ H :=
        mem_of_numericalConductor_le hH (by omega)
      refine ⟨⟨(z : ℕ) + (y : ℕ) - (m : ℕ), hmemH⟩,
        show k ≤ (z : ℕ) + (y : ℕ) - (m : ℕ) from by omega, m, rfl, ?_⟩
      apply Subtype.ext
      change (z : ℕ) + (y : ℕ) - (m : ℕ) + (m : ℕ) = (z : ℕ) + (y : ℕ)
      omega
    · rintro ⟨z, hz, y, hy, rfl⟩
      rw [hy]
      exact ⟨z, hz, m, hmX, rfl⟩
  have hf_eq : f Zk + f X = f Zk + AddPowerSemigroup.singleton m := by
    rw [← map_add, hZk_eq, map_add, addPowerSemigroup_addAut_singleton_eq_self hH f m]
  have hmin := congrArg setMinNat hf_eq
  rw [setMinNat_add, setMinNat_add, setMinNat_singleton, hmeq] at hmin
  omega

/-- Translate a nonempty subset $X \subseteq H \subseteq \mathbb{N}$ by subtracting $\min X$,
producing an element of $\mathcal{P}_0(\mathbb{N})$. -/
noncomputable def shiftToReducedNat {H : AddSubsemigroup ℕ} (X : AddPowerSemigroup H) :
    ReducedAddPowerMonoid ℕ :=
  ⟨(fun n : ℕ ↦ n - setMinNat X) '' (Subtype.val '' (X : Set H)), by
    obtain ⟨m, hmX, hmeq⟩ := setMinNat_mem X
    refine ⟨(m : ℕ), ⟨m, hmX, rfl⟩, ?_⟩
    change (m : ℕ) - setMinNat X = 0
    omega⟩

lemma mem_shiftToReducedNat {H : AddSubsemigroup ℕ} {X : AddPowerSemigroup H} {n : ℕ} :
    n ∈ shiftToReducedNat X ↔ ∃ x ∈ X, (x : ℕ) - setMinNat X = n := by
  change n ∈ (fun m : ℕ ↦ m - setMinNat X) '' (Subtype.val '' (X : Set H)) ↔ _
  simp only [Set.mem_image, exists_exists_and_eq_and]
  rfl

lemma shiftToReducedNat_add {H : AddSubsemigroup ℕ} (X Y : AddPowerSemigroup H) :
    shiftToReducedNat (X + Y) = shiftToReducedNat X + shiftToReducedNat Y := by
  ext n
  simp only [mem_shiftToReducedNat, ReducedAddPowerMonoid.mem_add, AddPowerSemigroup.mem_add,
    setMinNat_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    have hx_le := setMinNat_le hx
    have hy_le := setMinNat_le hy
    refine ⟨(x : ℕ) - setMinNat X, ⟨x, hx, rfl⟩, (y : ℕ) - setMinNat Y, ⟨y, hy, rfl⟩, ?_⟩
    change ((x : ℕ) - setMinNat X) + ((y : ℕ) - setMinNat Y) =
      ((x : ℕ) + (y : ℕ)) - (setMinNat X + setMinNat Y)
    omega
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have hx_le := setMinNat_le hx
    have hy_le := setMinNat_le hy
    refine ⟨x + y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
    change ((x : ℕ) + (y : ℕ)) - (setMinNat X + setMinNat Y) =
      ((x : ℕ) - setMinNat X) + ((y : ℕ) - setMinNat Y)
    omega

lemma shiftToReducedNat_singleton {H : AddSubsemigroup ℕ} (x : H) :
    shiftToReducedNat (AddPowerSemigroup.singleton x) = 0 := by
  ext n
  simp only [mem_shiftToReducedNat, AddPowerSemigroup.mem_singleton_iff, setMinNat_singleton,
    ReducedAddPowerMonoid.mem_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, rfl, rfl⟩; omega
  · rintro rfl; exact ⟨x, rfl, by omega⟩

lemma shiftToReducedNat_eq_of_tConjugacy {H : AddSubsemigroup ℕ}
    {X Y : AddPowerSemigroup H}
    (hXY : AddCon.tConjugacy (AddPowerSemigroup.cancellativeSubsemigroup H) X Y) :
    shiftToReducedNat X = shiftToReducedNat Y := by
  rw [AddCon.tConjugacy_apply] at hXY
  rcases hXY with rfl | ⟨U, hU, V, hV, hUV⟩
  · rfl
  · obtain ⟨u, rfl⟩ :=
      (AddPowerSemigroup.isAddRightRegular_iff_exists_singleton U).mp hU.2
    obtain ⟨v, rfl⟩ :=
      (AddPowerSemigroup.isAddRightRegular_iff_exists_singleton V).mp hV.2
    have h1 := congrArg shiftToReducedNat hUV
    rwa [shiftToReducedNat_add, shiftToReducedNat_add, shiftToReducedNat_singleton,
      shiftToReducedNat_singleton, add_zero, add_zero] at h1

/-- **Claim A in Theorem 4.3 of `arXiv:2604.26901`**:
for a numerical semigroup $H$ and $T$ the subsemigroup of cancellative elements of
$\mathcal{P}(H)$, the map $\phi \colon \mathcal{P}(H)/{\sim_T} \simeq^+ \mathcal{P}_0(\mathbb{N})$
sending $[X]$ to $X - \min X$ is an additive semigroup isomorphism. -/
noncomputable def tConjugacyQuotientAddEquivReducedNat {H : AddSubsemigroup ℕ}
    (hH : IsNumericalSemigroup H) :
    (AddCon.tConjugacy (AddPowerSemigroup.cancellativeSubsemigroup H)).Quotient ≃+
      ReducedAddPowerMonoid ℕ := by
  let c := AddCon.tConjugacy (AddPowerSemigroup.cancellativeSubsemigroup H)
  let fwd : c.Quotient → ReducedAddPowerMonoid ℕ :=
    fun q ↦ c.liftOn q shiftToReducedNat (fun _ _ h ↦ shiftToReducedNat_eq_of_tConjugacy h)
  have hfwd_bij : Function.Bijective fwd := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun A ↦ ?_⟩
    · induction q₁ using AddCon.induction_on with
      | H X =>
        induction q₂ using AddCon.induction_on with
        | H Y =>
          change shiftToReducedNat X = shiftToReducedNat Y at hq
          rw [AddCon.tConjugacy_mk_eq_iff]
          right
          let mX : H := ⟨setMinNat X, setMinNat_mem_subsemigroup X⟩
          let mY : H := ⟨setMinNat Y, setMinNat_mem_subsemigroup Y⟩
          refine ⟨AddPowerSemigroup.singleton mY,
            ⟨(AddPowerSemigroup.isAddLeftRegular_iff_exists_singleton _).mpr ⟨mY, rfl⟩,
             (AddPowerSemigroup.isAddRightRegular_iff_exists_singleton _).mpr ⟨mY, rfl⟩⟩,
            AddPowerSemigroup.singleton mX,
            ⟨(AddPowerSemigroup.isAddLeftRegular_iff_exists_singleton _).mpr ⟨mX, rfl⟩,
             (AddPowerSemigroup.isAddRightRegular_iff_exists_singleton _).mpr ⟨mX, rfl⟩⟩, ?_⟩
          ext z
          simp only [AddPowerSemigroup.mem_add, AddPowerSemigroup.mem_singleton_iff]
          refine ⟨?_, ?_⟩
          · rintro ⟨x, hx, _, rfl, rfl⟩
            have hx_mem : (x : ℕ) - setMinNat X ∈ shiftToReducedNat X :=
              mem_shiftToReducedNat.mpr ⟨x, hx, rfl⟩
            rw [hq, mem_shiftToReducedNat] at hx_mem
            obtain ⟨y, hy, hy_eq⟩ := hx_mem
            have hx_le := setMinNat_le hx
            have hy_le := setMinNat_le hy
            refine ⟨y, hy, mX, rfl, Subtype.ext ?_⟩
            change (y : ℕ) + setMinNat X = (x : ℕ) + setMinNat Y
            omega
          · rintro ⟨y, hy, _, rfl, rfl⟩
            have hy_mem : (y : ℕ) - setMinNat Y ∈ shiftToReducedNat Y :=
              mem_shiftToReducedNat.mpr ⟨y, hy, rfl⟩
            rw [← hq, mem_shiftToReducedNat] at hy_mem
            obtain ⟨x, hx, hx_eq⟩ := hy_mem
            have hx_le := setMinNat_le hx
            have hy_le := setMinNat_le hy
            refine ⟨x, hx, mY, rfl, Subtype.ext ?_⟩
            change (x : ℕ) + setMinNat Y = (y : ℕ) + setMinNat X
            omega
    · let k := numericalConductor H
      let X : AddPowerSemigroup H :=
        ⟨{h : H | ∃ a ∈ A, a + k = (h : ℕ)},
          ⟨⟨0 + k, mem_of_numericalConductor_le hH (by omega)⟩, 0, A.zero_mem, rfl⟩⟩
      have hminX : setMinNat X = k := by
        apply le_antisymm
        · have hle := setMinNat_le (X := X)
            (x := ⟨0 + k, mem_of_numericalConductor_le hH (by omega)⟩) ⟨0, A.zero_mem, rfl⟩
          change setMinNat X ≤ 0 + k at hle
          omega
        · obtain ⟨h₀, hh₀, hh₀_eq⟩ := setMinNat_mem X
          obtain ⟨a, _, ha_eq⟩ := hh₀
          change k ≤ setMinNat X
          omega
      refine ⟨(X : c.Quotient), ?_⟩
      change shiftToReducedNat X = A
      ext n
      simp only [mem_shiftToReducedNat, hminX]
      refine ⟨?_, ?_⟩
      · rintro ⟨h, ⟨a, ha, ha_eq⟩, rfl⟩
        have : (h : ℕ) - k = a := by omega
        rwa [this]
      · intro hnA
        refine ⟨⟨n + k, mem_of_numericalConductor_le hH (by omega)⟩, ⟨n, hnA, rfl⟩, ?_⟩
        change (n + k) - k = n
        omega
  let e := Equiv.ofBijective fwd hfwd_bij
  exact
    { toEquiv := e
      map_add' := fun q₁ q₂ ↦ by
        induction q₁ using AddCon.induction_on with
        | H X =>
          induction q₂ using AddCon.induction_on with
          | H Y =>
            simp only [e]
            exact shiftToReducedNat_add X Y }

/-- **Claim B in Theorem 4.3 of `arXiv:2604.26901`**:
for a numerical semigroup $H$ and an additive automorphism $f$ of $\mathcal{P}(H)$, the map
$r_f$ sending $[X]$ to $[f(X)]$ is an additive automorphism of $\mathcal{P}(H)/{\sim_T}$. -/
def tConjugacyQuotientAddAut {H : AddSubsemigroup ℕ}
    (hH : IsNumericalSemigroup H) (f : AddAut (AddPowerSemigroup H)) :
    AddAut (AddCon.tConjugacy (AddPowerSemigroup.cancellativeSubsemigroup H)).Quotient := by
  let c := AddCon.tConjugacy (AddPowerSemigroup.cancellativeSubsemigroup H)
  have hrel (g : AddAut (AddPowerSemigroup H)) {X Y : AddPowerSemigroup H} (hXY : c X Y) :
      c (g X) (g Y) := by
    rw [AddCon.tConjugacy_apply] at hXY ⊢
    rcases hXY with rfl | ⟨U, hU, V, hV, hUV⟩
    · exact Or.inl rfl
    · obtain ⟨u, rfl⟩ :=
        (AddPowerSemigroup.isAddRightRegular_iff_exists_singleton U).mp hU.2
      obtain ⟨v, rfl⟩ :=
        (AddPowerSemigroup.isAddRightRegular_iff_exists_singleton V).mp hV.2
      refine Or.inr ⟨AddPowerSemigroup.singleton u, hU, AddPowerSemigroup.singleton v, hV, ?_⟩
      rw [← addPowerSemigroup_addAut_singleton_eq_self hH g u,
        ← addPowerSemigroup_addAut_singleton_eq_self hH g v, ← map_add, ← map_add, hUV]
  let fwd : c.Quotient → c.Quotient :=
    fun q ↦ c.liftOn q (fun X ↦ (f X : c.Quotient)) (fun _ _ h ↦ (AddCon.eq c).mpr (hrel f h))
  let bwd : c.Quotient → c.Quotient :=
    fun q ↦ c.liftOn q (fun X ↦ (f.symm X : c.Quotient))
      (fun _ _ h ↦ (AddCon.eq c).mpr (hrel f.symm h))
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun q ↦ by
        induction q using AddCon.induction_on with
        | H X =>
          change ((f.symm (f X) : AddPowerSemigroup H) : c.Quotient) = (X : c.Quotient)
          rw [AddEquiv.symm_apply_apply]
      right_inv := fun q ↦ by
        induction q using AddCon.induction_on with
        | H Y =>
          change ((f (f.symm Y) : AddPowerSemigroup H) : c.Quotient) = (Y : c.Quotient)
          rw [AddEquiv.apply_symm_apply]
      map_add' := fun q₁ q₂ ↦ by
        induction q₁ using AddCon.induction_on with
        | H X =>
          induction q₂ using AddCon.induction_on with
          | H Y =>
            change ((f (X + Y) : AddPowerSemigroup H) : c.Quotient) =
              ((f X + f Y : AddPowerSemigroup H) : c.Quotient)
            rw [map_add] }

private def reducedAddPowerMonoidTopEquiv :
    ReducedAddPowerMonoid (⊤ : AddSubmonoid ℕ) ≃+ ReducedAddPowerMonoid ℕ where
  toFun X := ⟨Subtype.val '' (X : Set (⊤ : AddSubmonoid ℕ)), ⟨0, X.zero_mem, rfl⟩⟩
  invFun Y := ⟨{x : (⊤ : AddSubmonoid ℕ) | (x : ℕ) ∈ Y}, Y.zero_mem⟩
  left_inv X := by
    ext x
    change x ∈
        {z : (⊤ : AddSubmonoid ℕ) | (z : ℕ) ∈ Subtype.val '' (X : Set (⊤ : AddSubmonoid ℕ))} ↔
      x ∈ X
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv Y := by
    ext n
    change n ∈ Subtype.val '' ({x : (⊤ : AddSubmonoid ℕ) | (x : ℕ) ∈ Y} : Set _) ↔ n ∈ Y
    exact ⟨fun ⟨y, hy, hyn⟩ ↦ hyn ▸ hy, fun hn ↦ ⟨⟨n, trivial⟩, hn, rfl⟩⟩
  map_add' X₁ X₂ := by
    ext n
    change n ∈ Subtype.val '' (SetLike.coe (X₁ + X₂)) ↔
      n ∈ (⟨Subtype.val '' (X₁ : Set _), ⟨(0 : (⊤ : AddSubmonoid ℕ)), X₁.zero_mem, rfl⟩⟩ +
        ⟨Subtype.val '' (X₂ : Set _), ⟨(0 : (⊤ : AddSubmonoid ℕ)), X₂.zero_mem, rfl⟩⟩ :
          ReducedAddPowerMonoid ℕ)
    simp only [Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, rfl⟩
      exact ⟨(x₁ : ℕ), ⟨x₁, hx₁, rfl⟩, (x₂ : ℕ), ⟨x₂, hx₂, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
      exact ⟨x₁ + x₂, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, rfl⟩

/-- **Theorem 4.3 of `arXiv:2604.26901`** (`\label{thm:aut(P(S))-is-trivial}`, pointwise form):
for every numerical semigroup $H$, every additive automorphism $f$ of $\mathcal{P}(H)$ fixes
every element $X \in \mathcal{P}(H)$. -/
theorem addPowerSemigroup_addAut_apply_eq_self {H : AddSubsemigroup ℕ}
    (hH : IsNumericalSemigroup H) (f : AddAut (AddPowerSemigroup H))
    (X : AddPowerSemigroup H) :
    f X = X := by
  let c := AddCon.tConjugacy (AddPowerSemigroup.cancellativeSubsemigroup H)
  let φ : c.Quotient ≃+ ReducedAddPowerMonoid ℕ := tConjugacyQuotientAddEquivReducedNat hH
  let rf : AddAut c.Quotient := tConjugacyQuotientAddAut hH f
  let ψNat : AddAut (ReducedAddPowerMonoid ℕ) := φ.symm.trans (rf.trans φ)
  let ψTop : AddAut (ReducedAddPowerMonoid (⊤ : AddSubmonoid ℕ)) :=
    reducedAddPowerMonoidTopEquiv.trans (ψNat.trans reducedAddPowerMonoidTopEquiv.symm)
  have hψTop : ψTop = AddEquiv.refl _ :=
    (subsingleton_addAut_reducedAddPowerMonoid AddSubmonoid.isNumericalSemigroup_top).elim _ _
  have hψNat : ψNat = AddEquiv.refl _ := by
    apply AddEquiv.ext
    intro Y
    have h1 := DFunLike.congr_fun hψTop (reducedAddPowerMonoidTopEquiv.symm Y)
    exact reducedAddPowerMonoidTopEquiv.symm.injective
      (by simpa only [ψTop, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
        AddEquiv.refl_apply] using h1)
  have hrf : rf = AddEquiv.refl _ := by
    apply AddEquiv.ext
    intro q
    have h1 := DFunLike.congr_fun hψNat (φ q)
    exact φ.injective
      (by simpa only [ψNat, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
        AddEquiv.refl_apply] using h1)
  have hq_eq : (f X : c.Quotient) = (X : c.Quotient) := DFunLike.congr_fun hrf (X : c.Quotient)
  rw [AddCon.tConjugacy_mk_eq_iff] at hq_eq
  rcases hq_eq with hfx | ⟨U, hU, V, hV, hUV⟩
  · exact hfx
  · obtain ⟨u, rfl⟩ :=
      (AddPowerSemigroup.isAddRightRegular_iff_exists_singleton U).mp hU.2
    obtain ⟨v, rfl⟩ :=
      (AddPowerSemigroup.isAddRightRegular_iff_exists_singleton V).mp hV.2
    have hmin := congrArg setMinNat hUV
    rw [setMinNat_add, setMinNat_add, setMinNat_singleton, setMinNat_singleton] at hmin
    have hmin_f : setMinNat (f X) = setMinNat X := sInf_coe_addAut_apply hH f X
    have huv : u = v := Subtype.ext (by omega)
    subst huv
    exact hU.2 hUV

/-- **Theorem 4.3 of `arXiv:2604.26901`**:
$\mathrm{Aut}(\mathcal{P}(H))$ is trivial for every numerical semigroup $H$. -/
theorem subsingleton_addAut_addPowerSemigroup {H : AddSubsemigroup ℕ}
    (hH : IsNumericalSemigroup H) :
    Subsingleton (AddAut (AddPowerSemigroup H)) :=
  ⟨fun f g ↦ AddEquiv.ext fun X ↦
    (addPowerSemigroup_addAut_apply_eq_self hH f X).trans
      (addPowerSemigroup_addAut_apply_eq_self hH g X).symm⟩

end Section4LargePowerSemigroup

section Section5FutureConjecturesAndBenchmarks

/-- Canonical isomorphism consequence of Theorem 3.3:
for any numerical monoid $H$, $\mathrm{Aut}(\mathcal{P}_0(H))$ is canonically isomorphic to
$\mathrm{Aut}(H)$. -/
theorem isCanonicallyIsomorphicAut_reducedAddPowerMonoid_of_isNumericalSemigroup
    {H : AddSubmonoid ℕ} (hH : H.IsNumericalSemigroup) :
    ReducedAddPowerMonoid.IsCanonicallyIsomorphicAut H :=
  ReducedAddPowerMonoid.isCanonicallyIsomorphicAut_of_subsingleton
    (subsingleton_addAut_reducedAddPowerMonoid hH)

/-- Canonical isomorphism consequence of Theorem 4.3:
for any numerical semigroup $H$, $\mathrm{Aut}(\mathcal{P}(H))$ is canonically isomorphic to
$\mathrm{Aut}(H)$. -/
theorem isCanonicallyIsomorphicAut_addPowerSemigroup_of_isNumericalSemigroup
    {H : AddSubsemigroup ℕ} (hH : IsNumericalSemigroup H) :
    AddPowerSemigroup.IsCanonicallyIsomorphicAut H :=
  AddPowerSemigroup.isCanonicallyIsomorphicAut_of_subsingleton
    (subsingleton_addAut_addPowerSemigroup hH)

/-- **Consequence of Conjecture A**: under Tringali--Wen Conjecture A, both
$\mathrm{Aut}(\mathcal{P}(\mathbb{Z}))$ and $\mathrm{Aut}(\mathcal{P}_0(\mathbb{Z}))$ have
order $2$. -/
theorem conjectureA_implies_natCard_eq_two (hA : AddPowerSemigroup.ConjectureA) :
    Nat.card (AddAut (AddPowerSemigroup ℤ)) = 2 ∧
      Nat.card (AddAut (ReducedAddPowerMonoid ℤ)) = 2 :=
  ⟨AddPowerSemigroup.natCard_addAut_int_eq_two_of_conjectureA hA,
   AddPowerSemigroup.natCard_reducedAddAut_int_eq_two_of_conjectureA hA⟩

/-- **Consequence of Conjecture B**: under additive Tringali--Wen
Conjecture B, every additive automorphism of $\mathcal{P}(H)$ ($H$ a cancellative additive
monoid) restricts to an additive automorphism of $\mathcal{P}_{\mathrm{fin},0}(H)$. -/
def conjectureB_implies_restrict_reduced_and_fin.{u}
    (hB : AddPowerSemigroup.ConjectureB.{u}) {H : Type u} [AddMonoid H] [IsCancelAdd H]
    (f : AddAut (AddPowerSemigroup H)) :
    AddAut (ReducedFinAddPowerMonoid H) :=
  AddPowerSemigroup.restrictReducedFinAddEquivOfConjectureB hB f

/-- Concrete intended-domain witness for Theorem 3.3:
$\mathrm{Aut}(\mathcal{P}_0(\langle 2, 3 \rangle))$ is trivial. -/
theorem subsingleton_addAut_reducedAddPowerMonoid_twoThree :
    Subsingleton (AddAut (ReducedAddPowerMonoid twoThreeNumericalMonoid)) :=
  subsingleton_addAut_reducedAddPowerMonoid isNumericalSemigroup_twoThreeNumericalMonoid

/-- Concrete intended-domain witness for Theorem 4.3:
$\mathrm{Aut}(\mathcal{P}(\{2\} \cup \mathbb{N}_{\ge 4}))$ is trivial. -/
theorem subsingleton_addAut_addPowerSemigroup_evenAndAtLeastFour :
    Subsingleton (AddAut (AddPowerSemigroup evenAndAtLeastFour)) :=
  subsingleton_addAut_addPowerSemigroup isNumericalSemigroup_evenAndAtLeastFour

end Section5FutureConjecturesAndBenchmarks

end Papers.arxiv_2604_26901
