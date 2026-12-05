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

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.FinitaryRestriction
public import Papers.arxiv_2604_26901.NathansonInterval
public import Papers.arxiv_2604_26901.NumericalSemigroup

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finitary Two-Element Pair Rigidity and Fixed-Point Lemma for $\mathcal{P}_0(H)$

This module proves Tringali--Yan's finitary pair-rigidity theorem (2025, Lemma 2.4) for
reduced finitary power monoids $\mathcal{P}_{\mathrm{fin}, 0}(H)$ of additive submonoids
$H \le \mathbb{N}$ via Nathanson's scaled interval theorem, and combines it with finitary
restriction and Higgins's automorphism rigidity to establish Lemma `\ref{(0,x) fixed}` of
`arXiv:2604.26901`: every automorphism of $\mathcal{P}_0(H)$ ($H$ a numerical monoid) fixes
every two-element set $\{0, x\}$.

## Main declarations

- `Papers.arxiv_2604_26901.IsTwoElemZeroSet`: purely additive-monoid-theoretic predicate on
  $\mathcal{P}_{\mathrm{fin}, 0}(H)$ characterizing $\{0, x\}$ with $x \neq 0$.
- `Papers.arxiv_2604_26901.isTwoElemZeroSet_iff_exists_pair`: equivalence between
  `IsTwoElemZeroSet A` and $A = \{0, x\}$ for some $x \neq 0$ in $H \le \mathbb{N}$.
- `Papers.arxiv_2604_26901.exists_addAut_pair_eq_of_reducedFinAddAut`: every additive
  automorphism of $\mathcal{P}_{\mathrm{fin}, 0}(H)$ ($H \le \mathbb{N}$) acts on $\{0, x\}$
  via an additive automorphism of $H$ (Tringali--Yan 2025, Lemma 2.4).
- `Papers.arxiv_2604_26901.reducedAddPowerMonoid_addAut_pair_eq_self`: Lemma `\ref{(0,x) fixed}`
  of `arXiv:2604.26901`.

## Source correspondence

- Source paper: `sect_03.tex` (`arXiv:2604.26901`)
  - `\label{(0,x) fixed}` (`sect_03.tex:13-22`, incorporating Tringali--Yan 2025, Lemma 2.4):
    `IsTwoElemZeroSet`, `isTwoElemZeroSet_iff_exists_pair`,
    `exists_addAut_pair_eq_of_reducedFinAddAut`, `reducedAddPowerMonoid_addAut_pair_eq_self`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_26901

open scoped Pointwise

section NatFinsetBridge

private noncomputable def natFinset {H : AddSubmonoid ℕ} (X : ReducedFinAddPowerMonoid H) :
    Finset ℕ :=
  X.coe_finite.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩

private lemma mem_natFinset {H : AddSubmonoid ℕ} {X : ReducedFinAddPowerMonoid H} {n : ℕ} :
    n ∈ natFinset X ↔ ∃ h : n ∈ H, (⟨n, h⟩ : H) ∈ X := by
  simp only [natFinset, Finset.mem_map, Set.Finite.mem_toFinset, SetLike.mem_coe,
    Function.Embedding.coeFn_mk]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨m, hm⟩, hmX, rfl⟩
    exact ⟨hm, hmX⟩
  · rintro ⟨hm, hmX⟩
    exact ⟨⟨n, hm⟩, hmX, rfl⟩

private lemma mem_natFinset_of_mem {H : AddSubmonoid ℕ} {X : ReducedFinAddPowerMonoid H}
    {x : H} (hx : x ∈ X) : (x : ℕ) ∈ natFinset X :=
  mem_natFinset.mpr ⟨x.2, hx⟩

private lemma zero_mem_natFinset {H : AddSubmonoid ℕ} (X : ReducedFinAddPowerMonoid H) :
    0 ∈ natFinset X :=
  mem_natFinset_of_mem X.zero_mem

private lemma natFinset_subset_coe {H : AddSubmonoid ℕ} (X : ReducedFinAddPowerMonoid H) :
    (natFinset X : Set ℕ) ⊆ (H : Set ℕ) := by
  intro n hn
  obtain ⟨h, _⟩ := mem_natFinset.mp (Finset.mem_coe.mp hn)
  exact h

private lemma natFinset_injective {H : AddSubmonoid ℕ} :
    Function.Injective (natFinset (H := H)) := by
  intro X Y h
  ext ⟨n, hn⟩
  have hmem : n ∈ natFinset X ↔ n ∈ natFinset Y := by rw [h]
  simp only [mem_natFinset] at hmem
  exact ⟨fun hx ↦ (hmem.mp ⟨hn, hx⟩).2, fun hy ↦ (hmem.mpr ⟨hn, hy⟩).2⟩

private lemma natFinset_zero {H : AddSubmonoid ℕ} :
    natFinset (0 : ReducedFinAddPowerMonoid H) = {0} := by
  ext n
  simp only [mem_natFinset, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨hn, h0⟩
    have hval : ((⟨n, hn⟩ : H) : ℕ) = ((0 : H) : ℕ) :=
      congrArg Subtype.val (ReducedFinAddPowerMonoid.mem_zero_iff.mp h0)
    exact hval
  · rintro rfl
    exact ⟨H.zero_mem, (0 : ReducedFinAddPowerMonoid H).zero_mem⟩

private lemma natFinset_pair {H : AddSubmonoid ℕ} (x : H) :
    natFinset (ReducedFinAddPowerMonoid.pair x) = {0, (x : ℕ)} := by
  ext n
  simp only [mem_natFinset, ReducedFinAddPowerMonoid.mem_pair_iff, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨hn, h0 | hx⟩
    · left; exact congrArg Subtype.val h0
    · right; exact congrArg Subtype.val hx
  · rintro (rfl | rfl)
    · exact ⟨H.zero_mem, Or.inl rfl⟩
    · exact ⟨x.2, Or.inr rfl⟩

private lemma natFinset_add {H : AddSubmonoid ℕ} (X Y : ReducedFinAddPowerMonoid H) :
    natFinset (X + Y) = natFinset X + natFinset Y := by
  ext n
  simp only [mem_natFinset, ReducedFinAddPowerMonoid.mem_add, Finset.mem_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨hn, a, ha, b, hb, hab⟩
    refine ⟨(a : ℕ), mem_natFinset.mp (mem_natFinset_of_mem ha),
      (b : ℕ), mem_natFinset.mp (mem_natFinset_of_mem hb), ?_⟩
    exact congrArg Subtype.val hab
  · rintro ⟨a, ⟨haH, haX⟩, b, ⟨hbH, hbY⟩, rfl⟩
    exact ⟨H.add_mem haH hbH, ⟨a, haH⟩, haX, ⟨b, hbH⟩, hbY, rfl⟩

private lemma natFinset_nsmul {H : AddSubmonoid ℕ} (n : ℕ) (X : ReducedFinAddPowerMonoid H) :
    natFinset (n • X) = finsetNsmul n (natFinset X) := by
  induction n with
  | zero => rw [zero_nsmul, natFinset_zero, finsetNsmul_zero]
  | succ n ih => rw [succ_nsmul, natFinset_add, ih, finsetNsmul_succ]

private lemma card_natFinset {H : AddSubmonoid ℕ} (X : ReducedFinAddPowerMonoid H) :
    (natFinset X).card = (X : Set H).ncard := by
  rw [natFinset, Finset.card_map, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

private def ofNatFinset (H : AddSubmonoid ℕ) (F : Finset ℕ) (h0 : 0 ∈ F)
    (_hsub : ∀ z ∈ F, z ∈ H) : ReducedFinAddPowerMonoid H :=
  ⟨{x : H | (x : ℕ) ∈ F}, F.finite_toSet.preimage Subtype.val_injective.injOn, h0⟩

private lemma natFinset_ofNatFinset (H : AddSubmonoid ℕ) (F : Finset ℕ) (h0 : 0 ∈ F)
    (hsub : ∀ z ∈ F, z ∈ H) :
    natFinset (ofNatFinset H F h0 hsub) = F := by
  ext n
  rw [mem_natFinset]
  refine ⟨fun ⟨_, hnF⟩ ↦ hnF, fun hnF ↦ ⟨hsub n hnF, hnF⟩⟩

end NatFinsetBridge

section TwoElemCharacterization

/-- Purely additive-monoid-theoretic predicate on $\mathcal{P}_{\mathrm{fin}, 0}(H)$ holding for
$A$ iff $A \neq \{0\}$, $Y + A = 2 \cdot A$ has a unique solution, and the number of solutions to
$Y + n \cdot A = (2n) \cdot A$ is bounded by $2^{n - 1}$ for all sufficiently large $n$. -/
def IsTwoElemZeroSet {H : AddSubmonoid ℕ} (A : ReducedFinAddPowerMonoid H) : Prop :=
  A ≠ 0 ∧
    {Y : ReducedFinAddPowerMonoid H | Y + A = 2 • A}.ncard = 1 ∧
    ∃ N : ℕ, ∀ n ≥ N,
      {Y : ReducedFinAddPowerMonoid H | Y + n • A = (2 * n) • A}.ncard ≤ 2 ^ (n - 1)

private lemma isTwoElemZeroSet_map_iff {H K : AddSubmonoid ℕ}
    (ψ : ReducedFinAddPowerMonoid H ≃+ ReducedFinAddPowerMonoid K)
    (A : ReducedFinAddPowerMonoid H) :
    IsTwoElemZeroSet (ψ A) ↔ IsTwoElemZeroSet A := by
  have hne : ψ A ≠ 0 ↔ A ≠ 0 := by
    rw [ne_eq, ne_eq, ← map_zero ψ, ψ.injective.eq_iff]
  have hset1 :
      {Z : ReducedFinAddPowerMonoid K | Z + ψ A = 2 • ψ A} =
        ψ '' {Y : ReducedFinAddPowerMonoid H | Y + A = 2 • A} := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun hZ ↦ ?_, ?_⟩
    · refine ⟨ψ.symm Z, ψ.injective ?_, ψ.apply_symm_apply Z⟩
      rw [map_add, ψ.apply_symm_apply, hZ, map_nsmul]
    · rintro ⟨Y, hY, rfl⟩
      rw [← map_add, hY, map_nsmul]
  have hsetN (n : ℕ) :
      {Z : ReducedFinAddPowerMonoid K | Z + n • ψ A = (2 * n) • ψ A} =
        ψ '' {Y : ReducedFinAddPowerMonoid H | Y + n • A = (2 * n) • A} := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun hZ ↦ ?_, ?_⟩
    · refine ⟨ψ.symm Z, ψ.injective ?_, ψ.apply_symm_apply Z⟩
      rw [map_add, ψ.apply_symm_apply, map_nsmul, map_nsmul, hZ]
    · rintro ⟨Y, hY, rfl⟩
      rw [← map_nsmul, ← map_nsmul, ← map_add, hY]
  have hcard1 :
      {Z : ReducedFinAddPowerMonoid K | Z + ψ A = 2 • ψ A}.ncard =
        {Y : ReducedFinAddPowerMonoid H | Y + A = 2 • A}.ncard := by
    rw [hset1, Set.ncard_image_of_injective _ ψ.injective]
  have hcardN (n : ℕ) :
      {Z : ReducedFinAddPowerMonoid K | Z + n • ψ A = (2 * n) • ψ A}.ncard =
        {Y : ReducedFinAddPowerMonoid H | Y + n • A = (2 * n) • A}.ncard := by
    rw [hsetN n, Set.ncard_image_of_injective _ ψ.injective]
  simp only [IsTwoElemZeroSet, hne, hcard1, hcardN]

private lemma finsetNsmul_pair_eq_image (x : ℕ) :
    ∀ n : ℕ, finsetNsmul n ({0, x} : Finset ℕ) = (Finset.Icc 0 n).image (· * x)
  | 0 => by
    ext a
    simp only [finsetNsmul_zero, Finset.mem_singleton, Finset.Icc_self, Finset.image_singleton,
      zero_mul]
  | n + 1 => by
    rw [finsetNsmul_succ, finsetNsmul_pair_eq_image x n]
    ext a
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_Icc, Nat.zero_le, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, b, rfl | rfl, rfl⟩
      · exact ⟨i, by omega, by ring⟩
      · exact ⟨i + 1, by omega, by ring⟩
    · rintro ⟨i, hi, rfl⟩
      rcases eq_or_ne i (n + 1) with rfl | hne
      · exact ⟨n * x, ⟨n, le_rfl, rfl⟩, x, Or.inr rfl, by ring⟩
      · exact ⟨i * x, ⟨i, by omega, rfl⟩, 0, Or.inl rfl, by ring⟩

private lemma isTwoElemZeroSet_pair {H : AddSubmonoid ℕ} {x : H} (hx : x ≠ 0) :
    IsTwoElemZeroSet (ReducedFinAddPowerMonoid.pair x) := by
  have hx_pos : 0 < (x : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hx (Subtype.ext h0)
  have hne : ReducedFinAddPowerMonoid.pair x ≠ 0 := by
    intro h0
    have hmem : x ∈ (0 : ReducedFinAddPowerMonoid H) :=
      h0 ▸ ReducedFinAddPowerMonoid.mem_pair_iff.mpr (Or.inr rfl)
    exact hx (ReducedFinAddPowerMonoid.mem_zero_iff.mp hmem)
  have hset1 : {Y : ReducedFinAddPowerMonoid H |
      Y + ReducedFinAddPowerMonoid.pair x = 2 • ReducedFinAddPowerMonoid.pair x} =
      {ReducedFinAddPowerMonoid.pair x} := by
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hY ↦ natFinset_injective ?_, fun hY ↦ hY ▸ (two_nsmul _).symm⟩
    have hfin := congrArg natFinset hY
    rw [natFinset_add, natFinset_nsmul, natFinset_pair, finsetNsmul_pair_eq_image] at hfin
    ext a
    rw [natFinset_pair]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ha ↦ ?_, ?_⟩
    · have ha0 : a ∈ (Finset.Icc 0 2).image (· * (x : ℕ)) := by
        rw [← hfin]; exact Finset.mem_add.mpr ⟨a, ha, 0, Finset.mem_insert_self _ _, add_zero a⟩
      have hax : a + (x : ℕ) ∈ (Finset.Icc 0 2).image (· * (x : ℕ)) := by
        rw [← hfin]
        exact Finset.mem_add.mpr ⟨a, ha, (x : ℕ),
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩
      simp only [Finset.mem_image, Finset.mem_Icc, Nat.zero_le, true_and] at ha0 hax
      rcases ha0 with ⟨i, hi, rfl⟩
      rcases hax with ⟨j, hj, hij⟩
      have hij' : (i + 1) * (x : ℕ) = j * (x : ℕ) := by linarith
      have hi1 : i + 1 = j := Nat.mul_right_cancel hx_pos hij'
      interval_cases i
      · exact Or.inl (zero_mul _)
      · exact Or.inr (one_mul _)
      · omega
    · rintro (rfl | rfl)
      · exact zero_mem_natFinset Y
      · have h2x : 2 * (x : ℕ) ∈ (Finset.Icc 0 2).image (· * (x : ℕ)) :=
          Finset.mem_image.mpr ⟨2, Finset.mem_Icc.mpr ⟨Nat.zero_le 2, le_rfl⟩, rfl⟩
        rw [← hfin, Finset.mem_add] at h2x
        rcases h2x with ⟨y, hyY, b, hb, hyb⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · have hy0 : y ∈ (Finset.Icc 0 2).image (· * (x : ℕ)) := by
            rw [← hfin]
            exact Finset.mem_add.mpr ⟨y, hyY, 0, Finset.mem_insert_self _ _, add_zero y⟩
          have hyx : y + (x : ℕ) ∈ (Finset.Icc 0 2).image (· * (x : ℕ)) := by
            rw [← hfin]
            exact Finset.mem_add.mpr ⟨y, hyY, (x : ℕ),
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩
          simp only [Finset.mem_image, Finset.mem_Icc, Nat.zero_le, true_and] at hy0 hyx
          rcases hy0 with ⟨i, hi, rfl⟩
          rcases hyx with ⟨j, hj, hij⟩
          have hij' : (i + 1) * (x : ℕ) = j * (x : ℕ) := by linarith
          have hi1 : i + 1 = j := Nat.mul_right_cancel hx_pos hij'
          have hi_le1 : i ≤ 1 := by omega
          interval_cases i <;> omega
        · have hy_eq : y = 1 * (x : ℕ) := by linarith
          rwa [hy_eq, one_mul] at hyY
  refine ⟨hne, by rw [hset1, Set.ncard_singleton], 1, fun n hn ↦ ?_⟩
  let A := ReducedFinAddPowerMonoid.pair x
  let mid : Finset ℕ := (Finset.Icc 1 (n - 1)).image (· * (x : ℕ))
  let toSub : {Y : ReducedFinAddPowerMonoid H | Y + n • A = (2 * n) • A} → Finset ↥mid :=
    fun Y ↦ (natFinset Y.1).subtype (· ∈ mid)
  have htoSub_inj : Function.Injective toSub := by
    intro Y₁ Y₂ hsub
    apply Subtype.ext
    apply natFinset_injective
    have hY_props (Y : {Y : ReducedFinAddPowerMonoid H | Y + n • A = (2 * n) • A}) :
        0 ∈ natFinset Y.1 ∧ n * (x : ℕ) ∈ natFinset Y.1 ∧
          ∀ y ∈ natFinset Y.1, y = 0 ∨ y = n * (x : ℕ) ∨ y ∈ mid := by
      have hfin := congrArg natFinset Y.2
      rw [natFinset_add, natFinset_nsmul, natFinset_nsmul, natFinset_pair,
        finsetNsmul_pair_eq_image, finsetNsmul_pair_eq_image] at hfin
      refine ⟨zero_mem_natFinset Y.1, ?_, fun y hy ↦ ?_⟩
      · have h2nx : (2 * n) * (x : ℕ) ∈ (Finset.Icc 0 (2 * n)).image (· * (x : ℕ)) :=
          Finset.mem_image.mpr ⟨2 * n, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, rfl⟩
        rw [← hfin, Finset.mem_add] at h2nx
        rcases h2nx with ⟨y, hyY, b, hb, hyb⟩
        simp only [Finset.mem_image, Finset.mem_Icc, Nat.zero_le, true_and] at hb
        rcases hb with ⟨k, hk, rfl⟩
        have hy0 : y ∈ (Finset.Icc 0 (2 * n)).image (· * (x : ℕ)) := by
          rw [← hfin]
          refine Finset.mem_add.mpr ⟨y, hyY, 0 * (x : ℕ), ?_, by ring⟩
          exact Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, rfl⟩
        have hynx : y + n * (x : ℕ) ∈ (Finset.Icc 0 (2 * n)).image (· * (x : ℕ)) := by
          rw [← hfin]
          refine Finset.mem_add.mpr ⟨y, hyY, n * (x : ℕ), ?_, rfl⟩
          exact Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, rfl⟩
        simp only [Finset.mem_image, Finset.mem_Icc, Nat.zero_le, true_and] at hy0 hynx
        rcases hy0 with ⟨j, _, rfl⟩
        rcases hynx with ⟨m, hm, hjm⟩
        have hk_le : k ≤ n := hk
        have hm_le : m ≤ 2 * n := hm
        have hjk : (j + k) * (x : ℕ) = (2 * n) * (x : ℕ) := by linarith
        have hjk' : j + k = 2 * n := Nat.mul_right_cancel hx_pos hjk
        have hjm' : j + n = m := Nat.mul_right_cancel hx_pos (by linarith)
        have hjn : j = n := by omega
        rwa [hjn] at hyY
      · have hy0 : y ∈ (Finset.Icc 0 (2 * n)).image (· * (x : ℕ)) := by
          rw [← hfin]
          refine Finset.mem_add.mpr ⟨y, hy, 0 * (x : ℕ), ?_, by ring⟩
          exact Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, rfl⟩
        have hynx : y + n * (x : ℕ) ∈ (Finset.Icc 0 (2 * n)).image (· * (x : ℕ)) := by
          rw [← hfin]
          refine Finset.mem_add.mpr ⟨y, hy, n * (x : ℕ), ?_, rfl⟩
          exact Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, rfl⟩
        simp only [Finset.mem_image, Finset.mem_Icc, Nat.zero_le, true_and] at hy0 hynx
        rcases hy0 with ⟨j, _, rfl⟩
        rcases hynx with ⟨m, hm, hjm⟩
        have hjm' : j + n = m := Nat.mul_right_cancel hx_pos (by linarith)
        rcases eq_or_ne j 0 with rfl | hj0
        · exact Or.inl (zero_mul _)
        · rcases eq_or_ne j n with rfl | hjn
          · exact Or.inr (Or.inl rfl)
          · right; right
            exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    obtain ⟨h0₁, hnx₁, hall₁⟩ := hY_props Y₁
    obtain ⟨h0₂, hnx₂, hall₂⟩ := hY_props Y₂
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · rcases hall₁ y hy with rfl | rfl | hymid
      · exact h0₂
      · exact hnx₂
      · have hmem : (⟨y, hymid⟩ : ↥mid) ∈ toSub Y₁ := Finset.mem_subtype.mpr hy
        rw [hsub, Finset.mem_subtype] at hmem
        exact hmem
    · rcases hall₂ y hy with rfl | rfl | hymid
      · exact h0₁
      · exact hnx₁
      · have hmem : (⟨y, hymid⟩ : ↥mid) ∈ toSub Y₂ := Finset.mem_subtype.mpr hy
        rw [← hsub, Finset.mem_subtype] at hmem
        exact hmem
  have hmid_card : mid.card = n - 1 := by
    rw [Finset.card_image_of_injective _ (mul_left_injective₀ hx_pos.ne'), Nat.card_Icc]
    omega
  let S := {Y : ReducedFinAddPowerMonoid H | Y + n • A = (2 * n) • A}
  have hle : S.ncard ≤ Nat.card (Finset ↥mid) := by
    rw [← Nat.card_coe_set_eq S]
    exact Nat.card_le_card_of_injective toSub htoSub_inj
  rwa [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_coe, hmid_card] at hle

/-- Characterization of `IsTwoElemZeroSet A` in $\mathcal{P}_{\mathrm{fin}, 0}(H)$
($H \le \mathbb{N}$): `IsTwoElemZeroSet A` holds if and only if $A = \{0, x\}$ for some non-zero
$x \in H$. -/
theorem isTwoElemZeroSet_iff_exists_pair {H : AddSubmonoid ℕ}
    (A : ReducedFinAddPowerMonoid H) :
    IsTwoElemZeroSet A ↔ ∃ x : H, x ≠ 0 ∧ A = ReducedFinAddPowerMonoid.pair x := by
  refine ⟨fun ⟨hne, hcard1, N, hcardN⟩ ↦ ?_,
    by rintro ⟨x, hx, rfl⟩; exact isTwoElemZeroSet_pair hx⟩
  let F := natFinset A
  have h0F : 0 ∈ F := zero_mem_natFinset A
  have hF_ne_sing : F ≠ {0} := fun h ↦ hne (natFinset_injective (h.trans natFinset_zero.symm))
  have hcard_ge_two : 2 ≤ F.card := by
    by_contra hlt
    have hcard_le : F.card ≤ 1 := by omega
    have hcard_eq : F.card = 1 := le_antisymm hcard_le (Finset.card_pos.mpr ⟨0, h0F⟩)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard_eq
    have ha0 : a = 0 := by
      have : 0 ∈ ({a} : Finset ℕ) := by rw [← ha]; exact h0F
      exact (Finset.mem_singleton.mp this).symm
    subst ha0
    exact hF_ne_sing ha
  have hnot_three : ¬ 3 ≤ F.card := by
    intro h3
    obtain ⟨g, C₁, C₂, N₀, m', hg_pos, hm'_ge, hN₀⟩ :=
      exists_scaled_Icc_subset_finsetNsmul_of_three_le_card h0F h3
    rcases eq_or_lt_of_le hm'_ge with rfl | hm'_gt
    · have hmul_mem (b : ℕ) (hb : b ∈ F) : ∀ k : ℕ, k * b ∈ finsetNsmul k F := by
        intro k
        induction k with
        | zero => simp only [zero_mul, finsetNsmul_zero, Finset.mem_singleton]
        | succ k ih =>
          rw [Nat.succ_mul, finsetNsmul_succ]
          exact Finset.add_mem_add ih hb
      obtain ⟨_, hrest⟩ := hN₀ (max N₀ 1) (le_max_left _ _)
      have hF_le_2g : ∀ b ∈ F, b ≤ g * 2 := by
        intro b hb
        obtain ⟨jb, hjb_le, hjb_eq⟩ := hrest ((max N₀ 1) * b) (hmul_mem b hb (max N₀ 1))
        have hposN : 0 < max N₀ 1 := by omega
        have hmul_le : (max N₀ 1) * b ≤ (max N₀ 1) * (g * 2) := by
          calc
            (max N₀ 1) * b = g * jb := hjb_eq
            _ ≤ g * ((max N₀ 1) * 2) := Nat.mul_le_mul_left g hjb_le
            _ = (max N₀ 1) * (g * 2) := by ring
        exact Nat.le_of_mul_le_mul_left hmul_le hposN
      have hF_sub : F ⊆ {0, g, 2 * g} := by
        intro a ha
        have haN : a ∈ finsetNsmul (max N₀ 1) F :=
          finsetNsmul_subset_finsetNsmul_of_le h0F (le_max_right _ _)
            (by rwa [finsetNsmul_one])
        obtain ⟨j, _, rfl⟩ := hrest a haN
        have hgj_le : g * j ≤ g * 2 := hF_le_2g (g * j) ha
        have hj_le2 : j ≤ 2 := Nat.le_of_mul_le_mul_left hgj_le hg_pos
        interval_cases j
        · rw [mul_zero]; exact Finset.mem_insert_self 0 _
        · rw [mul_one]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self g _)
        · rw [mul_comm]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hF_eq : F = {0, g, 2 * g} := by
        apply Finset.eq_of_subset_of_card_le hF_sub
        have hle3 : ({0, g, 2 * g} : Finset ℕ).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ (Finset.card_singleton _).le)))
        omega
      have hg_mem_F : g ∈ F := by rw [hF_eq]; simp
      have h2g_mem_F : 2 * g ∈ F := by rw [hF_eq]; simp
      have hgH : g ∈ H := natFinset_subset_coe A (Finset.mem_coe.mpr hg_mem_F)
      have h2gH : 2 * g ∈ H := natFinset_subset_coe A (Finset.mem_coe.mpr h2g_mem_F)
      let Y₀ := ofNatFinset H {0, 2 * g} (Finset.mem_insert_self 0 _) (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        exacts [H.zero_mem, h2gH])
      have hY₀_ne : Y₀ ≠ A := by
        intro h
        have hfin : natFinset Y₀ = natFinset A := congrArg natFinset h
        dsimp only [Y₀] at hfin
        rw [natFinset_ofNatFinset] at hfin
        change ({0, 2 * g} : Finset ℕ) = F at hfin
        rw [hF_eq] at hfin
        have hg_mem : g ∈ ({0, 2 * g} : Finset ℕ) := by rw [hfin]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg_mem
        omega
      have hY₀_sol : Y₀ + A = 2 • A := by
        apply natFinset_injective (H := H)
        dsimp only [Y₀]
        rw [natFinset_add, natFinset_ofNatFinset, two_nsmul, natFinset_add]
        change ({0, 2 * g} : Finset ℕ) + F = F + F
        rw [hF_eq]
        ext z
        simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨a, ha | ha, b, hb | hb | hb, rfl⟩
          · exact ⟨0, by simp, 0, by simp, by omega⟩
          · exact ⟨0, by simp, g, by simp, by omega⟩
          · exact ⟨0, by simp, 2 * g, by simp, by omega⟩
          · exact ⟨2 * g, by simp, 0, by simp, by omega⟩
          · exact ⟨2 * g, by simp, g, by simp, by omega⟩
          · exact ⟨2 * g, by simp, 2 * g, by simp, by omega⟩
        · rintro ⟨a, ha | ha | ha, b, hb | hb | hb, rfl⟩
          · exact ⟨0, by simp, 0, by simp, by omega⟩
          · exact ⟨0, by simp, g, by simp, by omega⟩
          · exact ⟨0, by simp, 2 * g, by simp, by omega⟩
          · exact ⟨0, by simp, g, by simp, by omega⟩
          · exact ⟨2 * g, by simp, 0, by simp, by omega⟩
          · exact ⟨2 * g, by simp, g, by simp, by omega⟩
          · exact ⟨2 * g, by simp, 0, by simp, by omega⟩
          · exact ⟨2 * g, by simp, g, by simp, by omega⟩
          · exact ⟨2 * g, by simp, 2 * g, by simp, by omega⟩
      have hpair_sub : ({Y₀, A} : Set (ReducedFinAddPowerMonoid H)) ⊆
          {Y : ReducedFinAddPowerMonoid H | Y + A = 2 • A} := by
        intro Y hY
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
        rcases hY with hY | hY
        · rw [hY]; exact hY₀_sol
        · rw [hY]; exact (two_nsmul A).symm
      have hfin_sol1 : {Y : ReducedFinAddPowerMonoid H | Y + A = 2 • A}.Finite := by
        let toP : ReducedFinAddPowerMonoid H → AddPowerSemigroup H :=
          fun Y ↦ ⟨(Y : Set H), ⟨0, Y.2.2⟩⟩
        have hfin_set := AddPowerSemigroup.finite_setOf_add_eq
          (A := toP A) (B := toP (2 • A)) (2 • A).2.1
          ⟨0, A.2.2, fun _ _ h ↦ by simpa only [add_zero] using h⟩
        have hsub_pre : {Y : ReducedFinAddPowerMonoid H | Y + A = 2 • A} ⊆
            toP ⁻¹' {X : AddPowerSemigroup H | X + toP A = toP (2 • A)} :=
          fun Y hY ↦ SetLike.coe_injective (congrArg Subtype.val hY)
        exact (hfin_set.preimage fun Y₁ _ Y₂ _ h ↦
          SetLike.coe_injective (congrArg Subtype.val h)).subset hsub_pre
      have hpair_card : ({Y₀, A} : Set (ReducedFinAddPowerMonoid H)).ncard = 2 :=
        Set.ncard_pair hY₀_ne
      have hle2 : 2 ≤ {Y : ReducedFinAddPowerMonoid H | Y + A = 2 • A}.ncard := by
        linarith [Set.ncard_le_ncard hpair_sub hfin_sol1]
      omega
    · let n := max (max N₀ N) (C₁ + C₂ + 4)
      have hn_N₀ : N₀ ≤ n := (le_max_left N₀ N).trans (le_max_left _ _)
      have hn_N : N ≤ n := (le_max_right N₀ N).trans (le_max_left _ _)
      have hn_large : C₁ + C₂ + 4 ≤ n := le_max_right _ _
      have hn_pos : 1 ≤ n := by omega
      obtain ⟨hIcc, _⟩ := hN₀ n hn_N₀
      let z : Fin n → ℕ := fun i ↦ C₁ + 2 * i.1 + 1
      have hz_inj : Function.Injective z := fun i j hij ↦ Fin.ext (by dsimp [z] at hij; omega)
      have hz_mem (i : Fin n) :
          z i - 1 ∈ Finset.Icc C₁ (n * m' - C₂) ∧
          z i ∈ Finset.Icc C₁ (n * m' - C₂) ∧
          z i + 1 ∈ Finset.Icc C₁ (n * m' - C₂) := by
        have hm3 : n * 3 ≤ n * m' := Nat.mul_le_mul_left n hm'_gt
        have hi_lt : i.1 < n := i.2
        simp only [Finset.mem_Icc, z]
        omega
      let D : Finset ℕ := Finset.univ.image (fun i : Fin n ↦ g * z i)
      have hD_sub : D ⊆ finsetNsmul n F := by
        intro w hw
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        exact hIcc (z i) (hz_mem i).2.1
      have h0_not_D : 0 ∉ D := by
        intro h0D
        obtain ⟨i, _, hi0⟩ := Finset.mem_image.mp h0D
        have hz_pos : 0 < z i := by dsimp [z]; omega
        have : 0 < g * z i := Nat.mul_pos hg_pos hz_pos
        omega
      have h0_nsmulF : 0 ∈ finsetNsmul n F := by
        rw [← natFinset_nsmul]
        exact zero_mem_natFinset (n • A)
      have hmkY_sub (S : Finset (Fin n)) :
          ∀ w ∈ finsetNsmul n F \ S.image (fun i ↦ g * z i), w ∈ H := by
        intro w hw
        have hw' : w ∈ finsetNsmul n F := (Finset.mem_sdiff.mp hw).1
        rw [← natFinset_nsmul] at hw'
        exact natFinset_subset_coe (n • A) (Finset.mem_coe.mpr hw')
      let mkY : Finset (Fin n) → ReducedFinAddPowerMonoid H := fun S ↦
        ofNatFinset H ((finsetNsmul n F) \ S.image (fun i ↦ g * z i))
          (Finset.mem_sdiff.mpr ⟨h0_nsmulF,
            fun h0S ↦ h0_not_D (Finset.mem_image.mpr (by
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h0S
              exact ⟨i, Finset.mem_univ i, hi⟩))⟩)
          (hmkY_sub S)
      have hg_ne0 : g ≠ 0 := by omega
      have hmkY_inj : Function.Injective mkY := by
        intro S₁ S₂ h
        have hfin : natFinset (mkY S₁) = natFinset (mkY S₂) := congrArg natFinset h
        dsimp only [mkY] at hfin
        rw [natFinset_ofNatFinset, natFinset_ofNatFinset] at hfin
        have himg_sub (S : Finset (Fin n)) : S.image (fun i ↦ g * z i) ⊆ finsetNsmul n F :=
          fun w hw ↦ hD_sub (Finset.mem_image.mpr (by
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hw
            exact ⟨i, Finset.mem_univ i, hi⟩))
        have himg_eq : S₁.image (fun i ↦ g * z i) = S₂.image (fun i ↦ g * z i) := by
          rw [← Finset.sdiff_sdiff_eq_self (himg_sub S₁),
            ← Finset.sdiff_sdiff_eq_self (himg_sub S₂), hfin]
        exact Finset.image_injective ((mul_right_injective₀ hg_ne0).comp hz_inj) himg_eq
      have hmkY_sol (S : Finset (Fin n)) : mkY S + n • A = (2 * n) • A := by
        apply natFinset_injective (H := H)
        dsimp only [mkY]
        rw [natFinset_add, natFinset_ofNatFinset, natFinset_nsmul, natFinset_nsmul,
          two_mul, finsetNsmul_add]
        apply Finset.Subset.antisymm
        · exact Finset.add_subset_add Finset.sdiff_subset Finset.Subset.rfl
        · intro w hw
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hw
          by_cases huS : u ∈ S.image (fun i ↦ g * z i)
          · by_cases hvS : v ∈ S.image (fun i ↦ g * z i)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huS
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvS
              have hleft_not : g * (z i - 1) ∉ S.image (fun k ↦ g * z k) := by
                intro hmem
                obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
                have hzk : z k = z i - 1 := Nat.mul_left_cancel hg_pos hk
                dsimp [z] at hzk
                omega
              refine Finset.mem_add.mpr
                ⟨g * (z i - 1), Finset.mem_sdiff.mpr ⟨hIcc _ (hz_mem i).1, hleft_not⟩,
                 g * (z j + 1), hIcc _ (hz_mem j).2.2, ?_⟩
              have hzi_pos : 1 ≤ z i := by dsimp [z]; omega
              calc
                g * (z i - 1) + g * (z j + 1) =
                    g * ((z i - 1) + (z j + 1)) := (Nat.mul_add _ _ _).symm
                _ = g * (z i + z j) := by congr 1; omega
                _ = g * z i + g * z j := Nat.mul_add _ _ _
            · rw [add_comm]
              exact Finset.mem_add.mpr ⟨u, hu, v, Finset.mem_sdiff.mpr ⟨hv, hvS⟩, rfl⟩
          · exact Finset.mem_add.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, huS⟩, v, hv, rfl⟩
      let Sol := {Y : ReducedFinAddPowerMonoid H | Y + n • A = (2 * n) • A}
      have hfin_solN : Sol.Finite := by
        let toP : ReducedFinAddPowerMonoid H → AddPowerSemigroup H :=
          fun Y ↦ ⟨(Y : Set H), ⟨0, Y.2.2⟩⟩
        have hfin_set := AddPowerSemigroup.finite_setOf_add_eq
          (A := toP (n • A)) (B := toP ((2 * n) • A)) ((2 * n) • A).2.1
          ⟨0, (n • A).2.2, fun _ _ h ↦ by simpa only [add_zero] using h⟩
        have hsub_pre : Sol ⊆
            toP ⁻¹' {X : AddPowerSemigroup H | X + toP (n • A) = toP ((2 * n) • A)} :=
          fun Y hY ↦ SetLike.coe_injective (congrArg Subtype.val hY)
        exact (hfin_set.preimage fun Y₁ _ Y₂ _ h ↦
          SetLike.coe_injective (congrArg Subtype.val h)).subset hsub_pre
      have hpow_le : Nat.card (Finset (Fin n)) ≤ Sol.ncard := by
        have : Finite ↑Sol := hfin_solN.to_subtype
        rw [← Nat.card_coe_set_eq Sol]
        exact Nat.card_le_card_of_injective (fun S ↦ ⟨mkY S, hmkY_sol S⟩)
          (fun _ _ h ↦ hmkY_inj (congrArg Subtype.val h))
      rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin] at hpow_le
      have hbound := hcardN n hn_N
      have hpow_lt : 2 ^ (n - 1) < 2 ^ n :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      linarith
  have hF_card2 : F.card = 2 := le_antisymm (by omega) hcard_ge_two
  obtain ⟨a, b, hab, hFab⟩ := Finset.card_eq_two.mp hF_card2
  have h0_ab : 0 = a ∨ 0 = b := by
    have : 0 ∈ ({a, b} : Finset ℕ) := by rw [← hFab]; exact h0F
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  rcases h0_ab with rfl | rfl
  · have hb_mem_F : b ∈ F := by rw [hFab]; simp
    have hbH : b ∈ H := natFinset_subset_coe A (Finset.mem_coe.mpr hb_mem_F)
    refine ⟨⟨b, hbH⟩, fun hb0 ↦ hab (congrArg Subtype.val hb0).symm,
      natFinset_injective (H := H) ?_⟩
    rw [natFinset_pair]
    exact hFab
  · have ha_mem_F : a ∈ F := by rw [hFab]; simp
    have haH : a ∈ H := natFinset_subset_coe A (Finset.mem_coe.mpr ha_mem_F)
    refine ⟨⟨a, haH⟩, fun ha0 ↦ hab (congrArg Subtype.val ha0),
      natFinset_injective (H := H) ?_⟩
    rw [natFinset_pair, Finset.pair_comm]
    exact hFab

end TwoElemCharacterization

section FinitaryAutomorphismRigidity

private lemma nsmul_pair_add_pair_eq_iff {H : AddSubmonoid ℕ} {u w : H}
    (hu : u ≠ 0) (hw : w ≠ 0) (k : ℕ) :
    k • ReducedFinAddPowerMonoid.pair u + ReducedFinAddPowerMonoid.pair w =
      (2 * k + 1) • ReducedFinAddPowerMonoid.pair u ↔ w = (k + 1) • u := by
  have hu_pos : 0 < (u : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hu (Subtype.ext h0)
  have hw_pos : 0 < (w : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hw (Subtype.ext h0)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hfin := congrArg (natFinset (H := H)) h
    rw [natFinset_add, natFinset_nsmul, natFinset_nsmul, natFinset_pair, natFinset_pair,
      finsetNsmul_pair_eq_image, finsetNsmul_pair_eq_image] at hfin
    have hmax_mem : (2 * k + 1) * (u : ℕ) ∈
        (Finset.Icc 0 (2 * k + 1)).image (· * (u : ℕ)) :=
      Finset.mem_image.mpr ⟨2 * k + 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, rfl⟩
    rw [← hfin, Finset.mem_add] at hmax_mem
    rcases hmax_mem with ⟨_, hj, b, hb, hjb⟩
    simp only [Finset.mem_image, Finset.mem_Icc, Nat.zero_le, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hj hb
    rcases hj with ⟨j, hj_le, rfl⟩
    rcases hb with rfl | rfl
    · have : (2 * k + 1) * (u : ℕ) ≤ k * (u : ℕ) := by
        calc
          (2 * k + 1) * (u : ℕ) = j * (u : ℕ) + 0 := hjb.symm
          _ ≤ k * (u : ℕ) := by nlinarith
      nlinarith
    · have hkw_mem : k * (u : ℕ) + (w : ℕ) ∈
          (Finset.Icc 0 (2 * k + 1)).image (· * (u : ℕ)) := by
        rw [← hfin]
        refine Finset.mem_add.mpr ⟨k * (u : ℕ), ?_, (w : ℕ),
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩
        exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, rfl⟩
      simp only [Finset.mem_image, Finset.mem_Icc, Nat.zero_le, true_and] at hkw_mem
      rcases hkw_mem with ⟨m, hm_le, hmw⟩
      have hle1 : k * (u : ℕ) + (w : ℕ) ≤ (2 * k + 1) * (u : ℕ) := by
        calc
          k * (u : ℕ) + (w : ℕ) = m * (u : ℕ) := hmw.symm
          _ ≤ (2 * k + 1) * (u : ℕ) := Nat.mul_le_mul_right _ hm_le
      have hle2 : (2 * k + 1) * (u : ℕ) ≤ k * (u : ℕ) + (w : ℕ) := by
        calc
          (2 * k + 1) * (u : ℕ) = j * (u : ℕ) + (w : ℕ) := hjb.symm
          _ ≤ k * (u : ℕ) + (w : ℕ) := by nlinarith
      apply Subtype.ext
      change (w : ℕ) = ((k + 1) • u : ℕ)
      simp only [smul_eq_mul]
      nlinarith
  · subst h
    apply natFinset_injective (H := H)
    rw [natFinset_add, natFinset_nsmul, natFinset_nsmul, natFinset_pair, natFinset_pair,
      finsetNsmul_pair_eq_image, finsetNsmul_pair_eq_image]
    ext z
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_Icc, Nat.zero_le, true_and,
      Finset.mem_insert, Finset.mem_singleton, AddSubmonoidClass.coe_nsmul, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, b, rfl | rfl, rfl⟩
      · exact ⟨j, by omega, by ring⟩
      · exact ⟨j + (k + 1), by omega, by ring⟩
    · rintro ⟨m, hm, rfl⟩
      by_cases hmk : m ≤ k
      · exact ⟨m * (u : ℕ), ⟨m, hmk, rfl⟩, 0, Or.inl rfl, by ring⟩
      · have hsub_add : m - (k + 1) + (k + 1) = m := Nat.sub_add_cancel (by omega)
        exact ⟨(m - (k + 1)) * (u : ℕ), ⟨m - (k + 1), by omega, rfl⟩,
          (k + 1) * (u : ℕ), Or.inr rfl, by
          calc
            (m - (k + 1)) * (u : ℕ) + (k + 1) * (u : ℕ) =
                (m - (k + 1) + (k + 1)) * (u : ℕ) := (Nat.add_mul _ _ _).symm
            _ = m * (u : ℕ) := by rw [hsub_add]⟩

/-- **Tringali--Yan Finitary Pair-Rigidity Theorem** (2025, Lemma 2.4): for any additive submonoid
$H \le \mathbb{N}$ and any additive automorphism $\psi$ of $\mathcal{P}_{\mathrm{fin}, 0}(H)$,
there exists an additive automorphism $g$ of $H$ such that $\psi(\{0, x\}) = \{0, g(x)\}$ for all
$x \in H$. -/
theorem exists_addAut_pair_eq_of_reducedFinAddAut {H : AddSubmonoid ℕ}
    (ψ : AddAut (ReducedFinAddPowerMonoid H)) :
    ∃ g : AddAut H, ∀ x : H,
      ψ (ReducedFinAddPowerMonoid.pair x) = ReducedFinAddPowerMonoid.pair (g x) := by
  classical
  have hfwd (x : H) : ∃ y : H,
      ψ (ReducedFinAddPowerMonoid.pair x) = ReducedFinAddPowerMonoid.pair y ∧ (y = 0 ↔ x = 0) := by
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨0, by simp, Iff.rfl⟩
    · obtain ⟨y, hy0, hy_eq⟩ := (isTwoElemZeroSet_iff_exists_pair _).mp
        ((isTwoElemZeroSet_map_iff ψ _).mpr (isTwoElemZeroSet_pair hx0))
      exact ⟨y, hy_eq, ⟨fun h ↦ False.elim (hy0 h), fun h ↦ False.elim (hx0 h)⟩⟩
  have hbwd (y : H) : ∃ x : H,
      ψ.symm (ReducedFinAddPowerMonoid.pair y) = ReducedFinAddPowerMonoid.pair x := by
    by_cases hy0 : y = 0
    · subst hy0
      exact ⟨0, by simp⟩
    · obtain ⟨x', _, hx'_eq⟩ := (isTwoElemZeroSet_iff_exists_pair _).mp
        ((isTwoElemZeroSet_map_iff ψ.symm _).mpr (isTwoElemZeroSet_pair hy0))
      exact ⟨x', hx'_eq⟩
  let toFun : H → H := fun x ↦ Classical.choose (hfwd x)
  let invFun : H → H := fun y ↦ Classical.choose (hbwd y)
  have hto (x : H) :
      ψ (ReducedFinAddPowerMonoid.pair x) = ReducedFinAddPowerMonoid.pair (toFun x) :=
    (Classical.choose_spec (hfwd x)).1
  have hto_zero (x : H) : toFun x = 0 ↔ x = 0 :=
    (Classical.choose_spec (hfwd x)).2
  have hinv (y : H) :
      ψ.symm (ReducedFinAddPowerMonoid.pair y) = ReducedFinAddPowerMonoid.pair (invFun y) :=
    Classical.choose_spec (hbwd y)
  have hleft : Function.LeftInverse invFun toFun := fun x ↦
    ReducedFinAddPowerMonoid.pair_inj.mp (by rw [← hinv, ← hto, AddEquiv.symm_apply_apply])
  have hright : Function.RightInverse invFun toFun := fun y ↦
    ReducedFinAddPowerMonoid.pair_inj.mp (by rw [← hto, ← hinv, AddEquiv.apply_symm_apply])
  have hto_inj : Function.Injective toFun := hleft.injective
  have hnsmul : ∀ (k : ℕ) (u : H), toFun (k • u) = k • toFun u := by
    intro k
    induction k with
    | zero =>
      intro u
      rw [zero_nsmul, zero_nsmul, (hto_zero 0).mpr rfl]
    | succ k ih =>
      intro u
      by_cases hu0 : u = 0
      · subst hu0
        rw [(hto_zero 0).mpr rfl, smul_zero]
      · rcases eq_or_ne k 0 with rfl | hk0
        · rw [zero_add, one_nsmul, one_nsmul]
        · have hku_ne : (k + 1) • u ≠ 0 := by
            intro h0
            have hval := congrArg Subtype.val h0
            simp only [AddSubmonoidClass.coe_nsmul, smul_eq_mul, ZeroMemClass.coe_zero] at hval
            have hu_pos : 0 < (u : ℕ) := Nat.pos_of_ne_zero fun h ↦ hu0 (Subtype.ext h)
            nlinarith
          have hg_hku_ne : toFun ((k + 1) • u) ≠ 0 := (hto_zero _).not.mpr hku_ne
          have hgu_ne : toFun u ≠ 0 := (hto_zero _).not.mpr hu0
          have heq1 : k • ReducedFinAddPowerMonoid.pair u +
              ReducedFinAddPowerMonoid.pair ((k + 1) • u) =
              (2 * k + 1) • ReducedFinAddPowerMonoid.pair u :=
            (nsmul_pair_add_pair_eq_iff hu0 hku_ne k).mpr rfl
          have heq2 : k • ReducedFinAddPowerMonoid.pair (toFun u) +
              ReducedFinAddPowerMonoid.pair (toFun ((k + 1) • u)) =
              (2 * k + 1) • ReducedFinAddPowerMonoid.pair (toFun u) := by
            rw [← hto u, ← hto ((k + 1) • u), ← map_nsmul, ← map_add, heq1, map_nsmul]
          exact (nsmul_pair_add_pair_eq_iff hgu_ne hg_hku_ne k).mp heq2
  have hcross {u v : H} (hu : u ≠ 0) (hv : v ≠ 0) :
      (toFun v : ℕ) * (u : ℕ) = (toFun u : ℕ) * (v : ℕ) := by
    have hgu_pos : 0 < (toFun u : ℕ) :=
      Nat.pos_of_ne_zero fun h ↦ hu ((hto_zero u).mp (Subtype.ext h))
    have hgv_pos : 0 < (toFun v : ℕ) :=
      Nat.pos_of_ne_zero fun h ↦ hv ((hto_zero v).mp (Subtype.ext h))
    have heq_el : (toFun v : ℕ) • u = (toFun u : ℕ) • v := by
      apply hto_inj
      rw [hnsmul, hnsmul]
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_nsmul, smul_eq_mul]
      ring
    have hval := congrArg Subtype.val heq_el
    simp only [AddSubmonoidClass.coe_nsmul, smul_eq_mul] at hval
    exact hval
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    map_add' := fun x y ↦ by
      by_cases hx0 : x = 0
      · subst hx0; rw [zero_add, (hto_zero 0).mpr rfl, zero_add]
      · by_cases hy0 : y = 0
        · subst hy0; rw [add_zero, (hto_zero 0).mpr rfl, add_zero]
        · have hx_pos : 0 < (x : ℕ) := Nat.pos_of_ne_zero fun h ↦ hx0 (Subtype.ext h)
          have hxy0 : x + y ≠ 0 := by
            intro h0
            have hval := congrArg Subtype.val h0
            change (x : ℕ) + (y : ℕ) = 0 at hval
            omega
          have hc1 : (toFun (x + y) : ℕ) * (x : ℕ) = (toFun x : ℕ) * ((x + y : H) : ℕ) :=
            hcross hx0 hxy0
          have hc2 : (toFun y : ℕ) * (x : ℕ) = (toFun x : ℕ) * (y : ℕ) :=
            hcross hx0 hy0
          apply Subtype.ext
          change (toFun (x + y) : ℕ) = (toFun x : ℕ) + (toFun y : ℕ)
          have hmul : (toFun (x + y) : ℕ) * (x : ℕ) =
              ((toFun x : ℕ) + (toFun y : ℕ)) * (x : ℕ) := by
            calc
              (toFun (x + y) : ℕ) * (x : ℕ) = (toFun x : ℕ) * ((x : ℕ) + (y : ℕ)) := hc1
              _ = (toFun x : ℕ) * (x : ℕ) + (toFun x : ℕ) * (y : ℕ) := Nat.mul_add _ _ _
              _ = (toFun x : ℕ) * (x : ℕ) + (toFun y : ℕ) * (x : ℕ) := by rw [hc2]
              _ = ((toFun x : ℕ) + (toFun y : ℕ)) * (x : ℕ) := (Nat.add_mul _ _ _).symm
          exact Nat.mul_right_cancel hx_pos hmul },
    hto⟩

/-- **Lemma 3.1 of `arXiv:2604.26901`**: if $H$ is a numerical monoid and
$f$ is an additive automorphism of $\mathcal{P}_0(H)$, then $\{0, x\}$ is a fixed point of $f$ for
every $x \in H$. -/
theorem reducedAddPowerMonoid_addAut_pair_eq_self {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) (f : AddAut (ReducedAddPowerMonoid H)) (x : H) :
    f (ReducedAddPowerMonoid.pair x) = ReducedAddPowerMonoid.pair x := by
  let fFin : AddAut (ReducedFinAddPowerMonoid H) := ReducedAddPowerMonoid.restrictFinAddEquiv f
  obtain ⟨g, hg⟩ := exists_addAut_pair_eq_of_reducedFinAddAut fFin
  have hgx : g x = x := isNumericalSemigroup_monoid_addAut_apply hH g x
  have hfin_eq : fFin (ReducedFinAddPowerMonoid.pair x) = ReducedFinAddPowerMonoid.pair x := by
    rw [hg x, hgx]
  have hto_pair (y : H) :
      ReducedFinAddPowerMonoid.toReducedAddPowerMonoid (ReducedFinAddPowerMonoid.pair y) =
        ReducedAddPowerMonoid.pair y := by
    ext z
    simp [ReducedAddPowerMonoid.mem_pair_iff]
  calc
    f (ReducedAddPowerMonoid.pair x) =
        ReducedFinAddPowerMonoid.toReducedAddPowerMonoid
          (fFin (ReducedFinAddPowerMonoid.pair x)) := by
      rw [← hto_pair x]
      rfl
    _ = ReducedFinAddPowerMonoid.toReducedAddPowerMonoid (ReducedFinAddPowerMonoid.pair x) :=
      congrArg ReducedFinAddPowerMonoid.toReducedAddPowerMonoid hfin_eq
    _ = ReducedAddPowerMonoid.pair x := hto_pair x

end FinitaryAutomorphismRigidity

end Papers.arxiv_2604_26901
