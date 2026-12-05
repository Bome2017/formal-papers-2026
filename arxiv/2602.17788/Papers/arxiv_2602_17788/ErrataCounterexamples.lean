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

public import Papers.arxiv_2602_17788.BurnsideAndMatrix
public import Papers.arxiv_2602_17788.LargeCenter24
public import Papers.arxiv_2602_17788.TableOneDecompositions

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Literal Statement Errata

Formal counterexamples on genuine canonical loop and cocycle carriers witnessing every literal
mathematical discrepancy in `main.tex` (`arXiv:2602.17788v1`).
Each corresponding entry under `## Formalization Notes` in `Papers/arxiv-2602.17788/README.md`
references one of these theorems or the formalization-note witnesses in
`CocyclesAndAffineGroup.lean`, `ExactExtensions.lean`, `SmallOrderAndC4C2.lean`, and
`TableOneDecompositions.lean`.

## Main declarations

- `errata_upper_central_series_quotient_counterexample`: refutes
  `L / Z_{(i+1)}(L) = Z(L / Z_{(i)}(L))` (`main.tex:179`) on `Loop.LeftBolLoop8`.
- `errata_lem_stretched_z_eq_one_counterexample`, `errata_lem_stretched_nonexact_counterexample`:
  refute the literal statement of Lemma `lem:stretched` (`main.tex:139–141`) when `z = 1` or when
  `IsPExact L p d` fails.
- `errata_npl_20_inclusion_exclusion_counterexample`, `errata_table1_n16_omits_plus_one`:
  refute the order-20 `- 1` inclusion-exclusion formula (`main.tex:204`), the Table 1 row
  `n = 20` omission of `- 2` (`main.tex:995`), and the Table 1 row `n = 16` omission of `+ 1`
  (`main.tex:992–993`).
- `errata_lem_C4C2_stretched_p2_counterexample`: witnesses that Lemma `lem:C4C2` equation `(16)`
  (`main.tex:938–945`) fails when `p = 2` (and requires `p ≠ 2` and `p^d`).
- `errata_thm_large_center_24_cyclic_c8_counterexample`,
  `errata_thm_large_center_24_cyclic_c4_counterexample`: order-24 centrally nilpotent loops with
  cyclic centers `C_8` and `C_4` excluded from Theorem `thm:large-center-24` and Table 2
  (`main.tex:1025–1046`).
- `errata_appA_untwisted_b_counterexample`: shows the untwisted Appendix A formula
  `b_{ij} = \partial\tau(x_i, x_j)` (`main.tex:1118`) disagrees with
  `\mathbf{t}\mathbf{A} + \mathbf{b}` for nontrivial `\alpha`.
- `errata_ts_isPTame_literal_counterexample`: witnesses that `C_6` (`p = 2, 3`) and `C_10`
  (`p = 2`) fail `IsPTame`, so literal `(12) ∧ (13)` `TS` / `TSStretched` undercount orders
  `12, 18, 20, 24`.
-/

public section

namespace Papers.arxiv_2602_17788

private theorem powLeft_eq_pow_of_group {G : Type*} [Group G] (x : G) (k : ℕ) :
    Loop.powLeft G x k = x ^ k := by
  induction k with
  | zero => rw [Loop.powLeft_zero, pow_zero]
  | succ k ih => rw [Loop.powLeft_succ, pow_succ, ih]

private theorem natCard_set_eq_toFinset_card {α : Type*} [Finite α] (S : Set α) :
    Nat.card S = S.toFinite.toFinset.card := by
  have heq : ↥S ≃ ↥(S.toFinite.toFinset : Finset α) :=
    Equiv.subtypeEquivRight fun x ↦ (Set.Finite.mem_toFinset _).symm
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem natCard_centerTorsion_of_centerEquiv {L : Type*} [Loop L]
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (e : let _ := Loop.centerGroup L; Loop.center L ≃* Multiplicative A) (p : ℕ) :
    Nat.card (Loop.centerTorsion L p) = (Finset.univ.filter fun q : A ↦ p • q = 0).card := by
  let _ := Loop.centerGroup L
  have hmem : ∀ x : Loop.center L,
      x ∈ Loop.centerTorsion L p ↔ p • Multiplicative.toAdd (e x) = 0 := fun x ↦ by
    rw [Loop.mem_centerTorsion_iff, ← Loop.coe_pow_centerGroup]
    constructor
    · intro hx
      have hpow : x ^ p = 1 := Subtype.ext hx
      have hmap : (e x) ^ p = 1 := by rw [← map_pow, hpow, map_one]
      simpa [toAdd_pow] using congrArg Multiplicative.toAdd hmap
    · intro hx
      have hmap : (e x) ^ p = 1 :=
        Multiplicative.toAdd.injective (by rw [toAdd_pow, toAdd_one, hx])
      exact congrArg Subtype.val (e.injective ((map_pow e x p).trans (hmap.trans (map_one e).symm)))
  have heq : Loop.centerTorsion L p ≃ { q : A // p • q = 0 } :=
    { toFun := fun x ↦ ⟨Multiplicative.toAdd (e x.1), (hmem x.1).mp x.2⟩
      invFun := fun q ↦ ⟨e.symm (Multiplicative.ofAdd q.1), (hmem _).mpr (by simpa using q.2)⟩
      left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ Subtype.ext (by simp) }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem cartesianLoop_isCentrallyNilpotent {F A : Type*} [CommGroup F] [AddCommGroup A]
    (θ : NormCocycle F A) : Loop.IsCentrallyNilpotent (CartesianLoop θ) :=
  Loop.IsCentrallyNilpotent.of_centralExtension
    ⟨(CartesianLoop.isNuclearExtension θ).1.1,
     (CartesianLoop.isNuclearExtension θ).1.2.1,
     (CartesianLoop.isNuclearExtension θ).1.2.2⟩
    (by rw [CartesianLoop.range_inl_eq_centerSubloop]
        exact CartesianLoop.centerSubloop_subset_center _)
    (Loop.isCentrallyNilpotent_group_iff.mpr inferInstance)

private abbrev C3 := Multiplicative (ZMod 3)
private abbrev Vec2 (d : ℕ) := Fin d → ZMod 2
private def c3One : C3 := Multiplicative.ofAdd (1 : ZMod 3)
private def c3Two : C3 := Multiplicative.ofAdd (2 : ZMod 3)
private theorem c3One_ne_one : c3One ≠ 1 := by decide
private theorem c3Two_ne_one : c3Two ≠ 1 := by decide
private theorem c3One_ne_c3Two : c3One ≠ c3Two := by decide

private theorem c3_cases (x : C3) : x = 1 ∨ x = c3One ∨ x = c3Two := by
  have h : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 ∨
      Multiplicative.toAdd x = 2 := by
    generalize Multiplicative.toAdd x = a
    fin_cases a <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  rcases h with h0 | h1 | h2
  · exact Or.inl (Multiplicative.toAdd.injective h0)
  · exact Or.inr (Or.inl (Multiplicative.toAdd.injective h1))
  · exact Or.inr (Or.inr (Multiplicative.toAdd.injective h2))

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem vec2_add_self {d : ℕ} (v : Vec2 d) : v + v = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (v i)

private theorem two_nsmul_vec2 {d : ℕ} (v : Vec2 d) : 2 • v = 0 := by
  rw [two_smul]; exact vec2_add_self v

/-! ### 1. Upper Central Series Formula (`main.tex:179`) -/

/-- Counterexample to the literal upper central series quotient equation
`L / Z_{(i+1)}(L) = Z(L / Z_{(i)}(L))` (`main.tex:179`): on `L = Loop.LeftBolLoop8` at `i = 1`,
`|L / Z_{(2)}(L)| = 1` whereas `|Z(L / Z_{(1)}(L))| = 4` (in contrast to
`Loop.upperCentralSeriesSuccQuotientEquivCenter`, which proves
`Z_{(i+1)}(L) / Z_{(i)}(L) ≃* Z(L / Z_{(i)}(L))`). -/
theorem errata_upper_central_series_quotient_counterexample :
    Nat.card (Loop.Quotient (Loop.upperCentralSeries Loop.LeftBolLoop8 2)
      (Loop.isNormalSubloop_upperCentralSeries Loop.LeftBolLoop8 2)) = 1 ∧
    Nat.card (Loop.center (Loop.Quotient (Loop.upperCentralSeries Loop.LeftBolLoop8 1)
      (Loop.isNormalSubloop_upperCentralSeries Loop.LeftBolLoop8 1))) = 4 ∧
    Nat.card (Loop.Quotient (Loop.upperCentralSeries Loop.LeftBolLoop8 2)
      (Loop.isNormalSubloop_upperCentralSeries Loop.LeftBolLoop8 2)) ≠
    Nat.card (Loop.center (Loop.Quotient (Loop.upperCentralSeries Loop.LeftBolLoop8 1)
      (Loop.isNormalSubloop_upperCentralSeries Loop.LeftBolLoop8 1))) := by
  have h2_univ : Loop.upperCentralSeries Loop.LeftBolLoop8 2 = Set.univ :=
    (Loop.nilpotencyClass_le_iff Loop.LeftBolLoop8.isCentrallyNilpotent).mp
      Loop.LeftBolLoop8.nilpotencyClass_eq_two.le
  have hsub2 : Subsingleton (Loop.Quotient (Loop.upperCentralSeries Loop.LeftBolLoop8 2)
      (Loop.isNormalSubloop_upperCentralSeries Loop.LeftBolLoop8 2)) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Loop.Quotient.mk'_surjective _ x
    obtain ⟨b, rfl⟩ := Loop.Quotient.mk'_surjective _ y
    rw [Loop.Quotient.mk'_eq_mk'_iff, h2_univ]
    trivial
  have hcard_q2 : Nat.card (Loop.Quotient (Loop.upperCentralSeries Loop.LeftBolLoop8 2)
      (Loop.isNormalSubloop_upperCentralSeries Loop.LeftBolLoop8 2)) = 1 := Nat.card_unique
  have hq1_center : Loop.center (Loop.Quotient (Loop.upperCentralSeries Loop.LeftBolLoop8 1)
      (Loop.isNormalSubloop_upperCentralSeries Loop.LeftBolLoop8 1)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Loop.Quotient.mk'_surjective _ q
    exact (Loop.mem_upperCentralSeries_succ_iff Loop.LeftBolLoop8).mp
      (h2_univ ▸ Set.mem_univ x)
  have hcard_z1 : Nat.card (Loop.upperCentralSeries Loop.LeftBolLoop8 1) = 2 := by
    rw [Loop.upperCentralSeries_one]
    let e : Loop.center Loop.LeftBolLoop8 ≃ Bool :=
      { toFun := fun x ↦ x.1.c
        invFun := fun b ↦ ⟨⟨false, false, b⟩, Loop.LeftBolLoop8.mem_center_iff.mpr ⟨rfl, rfl⟩⟩
        left_inv := fun ⟨⟨a, b, c⟩, hx⟩ ↦ by
          obtain ⟨rfl, rfl⟩ := Loop.LeftBolLoop8.mem_center_iff.mp hx; rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hmul := (Loop.isNormalSubloop_upperCentralSeries Loop.LeftBolLoop8 1).natCard_eq_quotient_mul
  have h8 : Nat.card Loop.LeftBolLoop8 = 8 := by
    let e8 : Loop.LeftBolLoop8 ≃ Bool × Bool × Bool :=
      { toFun := fun x ↦ (x.a, x.b, x.c)
        invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e8, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
      Fintype.card_bool]
  rw [h8, hcard_z1] at hmul
  have hcard_q1 : Nat.card (Loop.Quotient (Loop.upperCentralSeries Loop.LeftBolLoop8 1)
      (Loop.isNormalSubloop_upperCentralSeries Loop.LeftBolLoop8 1)) = 4 := by omega
  have hcard_c1 : Nat.card (Loop.center (Loop.Quotient
      (Loop.upperCentralSeries Loop.LeftBolLoop8 1)
      (Loop.isNormalSubloop_upperCentralSeries Loop.LeftBolLoop8 1))) = 4 := by
    rw [hq1_center, Nat.card_congr (Equiv.Set.univ _), hcard_q1]
  exact ⟨hcard_q2, hcard_c1, by rw [hcard_q2, hcard_c1]; decide⟩

/-! ### 2. Literal Statement of Lemma `lem:stretched` (`main.tex:139–141`) -/

private def c2C4Cocycle : NormCocycle (Multiplicative (ZMod 2)) (Fin 1 → ZMod 2) where
  toFun p := if p.1 = 1 ∨ p.2 = 1 then 0 else fun _ ↦ 1
  map_one_left' _ := by simp only [true_or, ↓reduceIte]
  map_one_right' _ := by simp only [or_true, ↓reduceIte]

/-- Counterexample to the literal statement of Lemma `lem:stretched`
(`main.tex` lines 139–141) showing `z ≠ 1` cannot be omitted. -/
theorem errata_lem_stretched_z_eq_one_counterexample :
    ∃ (F L : Type) (_ : Loop F) (_ : Finite F) (_ : Loop L) (_ : Finite L)
      (A : Set L) (hsub : Loop.IsSubloop A) (hZ : A ⊆ Loop.center L)
      (_ : Nonempty (let _ := Loop.subloopLoop L hsub; Multiplicative (Fin 1 → ZMod 2) ≃* A))
      (eQ : Loop.Quotient A (Loop.isNormalSubloop_of_subset_center hsub hZ) ≃* F),
      Nat.Prime 2 ∧ Nat.Prime 3 ∧ (2 : ℕ) ≠ 3 ∧
      Loop.IsCentrallyNilpotent F ∧ Loop.IsCentrallyNilpotent L ∧
      IsPExact L 2 1 ∧
      (∃ z ∈ Loop.centerTorsionSet F 3,
        ∀ u : L, eQ (Loop.Quotient.mk' (Loop.isNormalSubloop_of_subset_center hsub hZ) u) = z →
          u ∈ Loop.center L) ∧
      ¬ IsStretchedTowards L 2 1 3 := by
  let F := Multiplicative (ZMod 2); let L := CartesianLoop c2C4Cocycle
  have hZ2 : Loop.centerTorsionSet L 2 = CartesianLoop.centerSubloop c2C4Cocycle := by
    ext p; constructor
    · intro hp
      rw [← CartesianLoop.eta p,
        CartesianLoop.mem_centerTorsionSet_iff c2C4Cocycle two_nsmul_vec2] at hp
      have hsum := hp.2.2.2.2.2; by_contra hne
      have hpf : p.fst = Multiplicative.ofAdd (1 : ZMod 2) := by
        rcases zmod2_eq_zero_or_one (Multiplicative.toAdd p.fst) with h0 | h1
        · exact absurd (Multiplicative.toAdd.injective h0) hne
        · exact Multiplicative.toAdd.injective h1
      rw [hpf, Finset.sum_range_succ, Finset.sum_range_one, Loop.powLeft_zero, Loop.powLeft_one,
        c2C4Cocycle.map_one_left, zero_add] at hsum
      have hne1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
      have hval : c2C4Cocycle (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) 0 = 1 := by
        change (if Multiplicative.ofAdd (1 : ZMod 2) = 1 ∨ Multiplicative.ofAdd (1 : ZMod 2) = 1
          then (0 : Fin 1 → ZMod 2) else fun _ ↦ 1) 0 = 1
        simp only [hne1, or_self, ↓reduceIte]
      have h0 := congrFun hsum 0; rw [hval, Pi.zero_apply] at h0
      exact (by decide : (1 : ZMod 2) ≠ 0) h0
    · intro hp
      refine ⟨by rw [← CartesianLoop.eta p, hp]; exact CartesianLoop.inl_mem_center _ p.snd, ?_⟩
      rw [Loop.powLeft_succ, Loop.powLeft_one]
      exact CartesianLoop.ext (by rw [CartesianLoop.mul_fst, hp, mul_one, CartesianLoop.one_fst])
        (by rw [CartesianLoop.mul_snd, hp, c2C4Cocycle.map_one_left, add_zero, vec2_add_self,
          CartesianLoop.one_snd])
  have hex : IsPExact L 2 1 := by
    rw [isPExact_def, ← Loop.natCard_centerTorsionSet_eq, hZ2]
    let _ := Loop.subloopLoop L (CartesianLoop.isSubloop_centerSubloop c2C4Cocycle)
    rw [← Nat.card_congr (CartesianLoop.centerSubloopEquiv c2C4Cocycle).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hnot_st : ¬ IsStretchedTowards L 2 1 3 := fun hst ↦ by
    rw [isStretchedTowards_def] at hst; have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨d, hd⟩ := Loop.natCard_centerTorsion_eq_prime_pow L (p := 3)
    have hL4 : Nat.card L = 4 := by
      rw [CartesianLoop.natCard, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
        Nat.card_fun, Nat.card_zmod, Nat.card_fin]; norm_num
    have hdvd : 3 ^ d ∣ 4 := by
      rw [← hd, ← Loop.natCard_centerTorsionSet_eq, ← hL4]
      exact (Loop.isNormalSubloop_centerTorsionSet L 3).natCard_dvd
    have hd_pos : 1 ≤ d := by
      by_contra hd0; have h0 : d = 0 := by omega
      subst h0; rw [pow_zero] at hd; have := hst.2; omega
    have h3dvd : 3 ∣ 4 := (dvd_pow_self 3 (by omega)).trans hdvd; revert h3dvd; decide
  refine ⟨F, L, inferInstance, inferInstance, inferInstance, inferInstance,
    CartesianLoop.centerSubloop c2C4Cocycle, CartesianLoop.isSubloop_centerSubloop c2C4Cocycle,
    CartesianLoop.centerSubloop_subset_center c2C4Cocycle,
    ⟨CartesianLoop.centerSubloopEquiv c2C4Cocycle⟩, CartesianLoop.quotientEquiv c2C4Cocycle,
    Nat.prime_two, by decide, by decide, Loop.isCentrallyNilpotent_group_iff.mpr inferInstance,
    cartesianLoop_isCentrallyNilpotent c2C4Cocycle, hex, ?_, hnot_st⟩
  refine ⟨1, (Loop.isSubloop_centerTorsionSet F 3).one_mem, fun u hu ↦ ?_⟩
  rw [CartesianLoop.quotientEquiv_mk'] at hu
  exact CartesianLoop.centerSubloop_subset_center c2C4Cocycle hu

/-- Counterexample to the literal statement of Lemma `lem:stretched`
(`main.tex` lines 139–141) showing `p^d`-exactness of `L` cannot
be omitted. -/
theorem errata_lem_stretched_nonexact_counterexample :
    ∃ (F L : Type) (_ : Loop F) (_ : Finite F) (_ : Loop L) (_ : Finite L)
      (A : Set L) (hsub : Loop.IsSubloop A) (hZ : A ⊆ Loop.center L)
      (_ : Nonempty (let _ := Loop.subloopLoop L hsub; Multiplicative (Fin 1 → ZMod 2) ≃* A))
      (eQ : Loop.Quotient A (Loop.isNormalSubloop_of_subset_center hsub hZ) ≃* F),
      Nat.Prime 2 ∧ Nat.Prime 3 ∧ (2 : ℕ) ≠ 3 ∧
      Loop.IsCentrallyNilpotent F ∧ Loop.IsCentrallyNilpotent L ∧
      (∃ z ∈ Loop.centerTorsionSet F 3, z ≠ 1 ∧
        ∀ u : L, eQ (Loop.Quotient.mk' (Loop.isNormalSubloop_of_subset_center hsub hZ) u) = z →
          u ∈ Loop.center L) ∧
      ¬ IsPExact L 2 1 ∧
      ¬ IsStretchedTowards L 2 1 3 := by
  let F := Multiplicative (ZMod 2 × ZMod 3); let θ : NormCocycle F (Fin 1 → ZMod 2) := 0
  let L := CartesianLoop θ
  have hall_center : ∀ u : L, u ∈ Loop.center L := fun u ↦ by
    rw [← CartesianLoop.eta u, CartesianLoop.mem_center_iff]
    exact ⟨by rw [Loop.center_group_eq]; exact Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _,
      fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let z₃ : F := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 3))
  have hz₃ : z₃ ∈ Loop.centerTorsionSet F 3 :=
    ⟨by rw [Loop.center_group_eq]; exact Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _,
     by rw [powLeft_eq_pow_of_group]; decide⟩
  have hnot_ex : ¬ IsPExact L 2 1 := fun hex ↦ by
    rw [isPExact_def, ← Loop.natCard_centerTorsionSet_eq] at hex
    have hmem2 : ∀ z : F, z ^ 2 = 1 → ∀ a : Fin 1 → ZMod 2,
        CartesianLoop.mk (θ := θ) z a ∈ Loop.centerTorsionSet L 2 := fun z hz a ↦ by
      rw [CartesianLoop.mem_centerTorsionSet_iff θ two_nsmul_vec2]
      exact ⟨⟨by rw [Loop.center_group_eq]; exact Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _,
        by rwa [powLeft_eq_pow_of_group]⟩,
        fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, by simp [θ]⟩
    let x₂ : F := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 3))
    let f : Fin 3 → Loop.centerTorsionSet L 2 :=
      ![⟨CartesianLoop.mk 1 0, hmem2 1 (one_pow 2) 0⟩,
        ⟨CartesianLoop.mk 1 (fun _ ↦ 1), hmem2 1 (one_pow 2) (fun _ ↦ 1)⟩,
        ⟨CartesianLoop.mk x₂ 0, hmem2 x₂ (by decide) 0⟩]
    have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
      intro i
      fin_cases i <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    have hinj : Function.Injective f := fun i j hij ↦ by
      have hx2 : (1 : F) ≠ x₂ := by decide
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
      · rfl
      · exact absurd (congrFun (congrArg (fun p : Loop.centerTorsionSet L 2 ↦ p.1.snd) hij) 0)
          (by decide : (0 : ZMod 2) ≠ 1)
      · exact absurd (congrArg (fun p : Loop.centerTorsionSet L 2 ↦ p.1.fst) hij) hx2
      · exact absurd (congrFun (congrArg (fun p : Loop.centerTorsionSet L 2 ↦ p.1.snd) hij) 0)
          (by decide : (1 : ZMod 2) ≠ 0)
      · rfl
      · exact absurd (congrArg (fun p : Loop.centerTorsionSet L 2 ↦ p.1.fst) hij) hx2
      · exact absurd (congrArg (fun p : Loop.centerTorsionSet L 2 ↦ p.1.fst) hij) hx2.symm
      · exact absurd (congrArg (fun p : Loop.centerTorsionSet L 2 ↦ p.1.fst) hij) hx2.symm
      · rfl
    have hle := Nat.card_le_card_of_injective f hinj; rw [Nat.card_fin, hex] at hle; omega
  refine ⟨F, L, inferInstance, inferInstance, inferInstance, inferInstance,
    CartesianLoop.centerSubloop θ, CartesianLoop.isSubloop_centerSubloop θ,
    CartesianLoop.centerSubloop_subset_center θ, ⟨CartesianLoop.centerSubloopEquiv θ⟩,
    CartesianLoop.quotientEquiv θ, Nat.prime_two, by decide, by decide,
    Loop.isCentrallyNilpotent_group_iff.mpr inferInstance, cartesianLoop_isCentrallyNilpotent θ,
    ⟨z₃, hz₃, by decide, fun u _ ↦ hall_center u⟩, hnot_ex, fun hst ↦ hnot_ex hst.1⟩

/-! ### 3. Order 16 and Order 20 Formula Errata (`main.tex:204, 992–995`) -/

/-- Counterexample to the literal order-20 inclusion-exclusion formula (`main.tex:204`, which
writes `- 1` instead of `- 2`) and Table 1 row `n = 20` (`main.tex:995`, which omits `- 2`). -/
theorem errata_npl_20_inclusion_exclusion_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    (Nat.card (NPL 20) + 1 ≠
      Nat.card (NPLPrimePow 20 2 1) + Nat.card (NPLPrimePow 20 2 2) +
        Nat.card (NPLPrimePow 20 5 1)) ∧
    (Nat.card (NPL 20) ≠
      TS 10 2 1 + TS 4 5 1 + Nat.card (QClassPrimePow (Multiplicative (ZMod 5)) 2 2)) := by
  intro _
  have h1 := natCard_npl_20
  have h2 := natCard_npl_20_ts
  exact ⟨by omega, by omega⟩

/-- Counterexample to the printed strategy in Table 1 row `n = 16` (`main.tex:992–993`), which
omits `+ 1` for the elementary abelian group `[C_2^4] ∈ \NPL(16, 16)`. -/
theorem errata_table1_n16_omits_plus_one :
    Nat.card (NPL 16) ≠
      TS 2 2 3 + TS 4 2 2 + TS 8 2 1 + Nat.card (QExact C4C2 2 1) := by
  have h16 := natCard_npl_16
  omega

/-! ### 4. Lemma `lem:C4C2` Equation `(16)` at `p = 2` (`main.tex:938–945`) -/

private theorem natCard_oorbits_c4c2_le (z : C4C2) (hz : z ∈ Loop.centerTorsionSet C4C2 2)
    (S : Fin 4 → C4C2) (hcov : ∀ x : C4C2, ∃ s : Fin 4, x = S s ∨ x = S s * z) :
    Nat.card (OOrbits C4C2 2 1 2 z hz) ≤ 2 ^ 24 := by
  have hsurj : Function.Surjective (OOrbits.mk (F := C4C2) (p := 2) (d := 1) (r := 2) (z := z)
      (hz := hz)) := by
    intro o; induction o using OOrbits.ind with | _ θ => exact ⟨θ, rfl⟩
  have hle1 : Nat.card (OOrbits C4C2 2 1 2 z hz) ≤ Nat.card (restrictedCocycles C4C2 2 1 2 z) :=
    Nat.card_le_card_of_injective _ (Function.injective_surjInv hsurj)
  let toTuple : restrictedCocycles C4C2 2 1 2 z →
      (C4C2 → ZMod 2) × (Fin 4 × Fin 4 → ZMod 2) := fun θ ↦
    (fun x ↦ θ.1 (z, x) 0, fun p ↦ θ.1 (S p.1, S p.2) 0)
  have hinj : Function.Injective toTuple := fun θ₁ θ₂ h ↦ by
    apply Subtype.ext; apply NormCocycle.ext_curry; intro x y
    have hzx : ∀ w : C4C2, θ₁.1 (z, w) = θ₂.1 (z, w) := fun w ↦ by
      ext i; fin_cases i; exact congrFun (congrArg Prod.fst h) w
    have hSS : ∀ s₁ s₂ : Fin 4, θ₁.1 (S s₁, S s₂) = θ₂.1 (S s₁, S s₂) := fun s₁ s₂ ↦ by
      ext i; fin_cases i; exact congrFun (congrArg Prod.snd h) (s₁, s₂)
    obtain ⟨⟨hc1₁, hc2₁, _, hc4₁⟩, _⟩ := mem_restrictedCocycles_self_iff.mp θ₁.2
    obtain ⟨⟨hc1₂, hc2₂, _, hc4₂⟩, _⟩ := mem_restrictedCocycles_self_iff.mp θ₂.2
    have hxz : ∀ w : C4C2, θ₁.1 (w, z) = θ₂.1 (w, z) := fun w ↦
      (hc1₁ w).symm.trans ((hzx w).trans (hc1₂ w))
    have hSy : ∀ s₁ : Fin 4, ∀ w : C4C2, θ₁.1 (S s₁, w) = θ₂.1 (S s₁, w) := fun s₁ w ↦ by
      obtain ⟨s₂, rfl | rfl⟩ := hcov w
      · exact hSS s₁ s₂
      · have h1 := hc2₁ (S s₁) (S s₂)
        have h2 := hc2₂ (S s₁) (S s₂)
        rw [hSS s₁ s₂, hxz (S s₁ * S s₂), hxz (S s₂)] at h1
        exact add_left_cancel (h1.symm.trans h2)
    obtain ⟨s₁, rfl | rfl⟩ := hcov x
    · exact hSy s₁ y
    · have h1 := hc4₁ (S s₁) y
      have h2 := hc4₂ (S s₁) y
      rw [mul_comm z (S s₁)] at h1 h2
      rw [hzx (S s₁), hSy s₁ y, hzx (S s₁ * y)] at h1
      exact add_left_cancel (h1.trans h2.symm)
  have hle2 := Nat.card_le_card_of_injective toTuple hinj
  have hcardT : Nat.card ((C4C2 → ZMod 2) × (Fin 4 × Fin 4 → ZMod 2)) = 2 ^ 24 := by
    have hC4C2 : Nat.card C4C2 = 8 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_prod, Nat.card_zmod, hC4C2,
      Nat.card_fin]
    norm_num
  exact hle1.trans (hle2.trans hcardT.le)

private theorem c4c2_cov_z1 : ∀ x : C4C2, ∃ s : Fin 4,
    x = ![1, Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1),
        Multiplicative.ofAdd (1, 1)] s ∨
    x = ![1, Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1),
        Multiplicative.ofAdd (1, 1)] s * c4c2Z1 := by decide

private theorem c4c2_cov_z2 : ∀ x : C4C2, ∃ s : Fin 4,
    x = ![1, Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (2, 0),
        Multiplicative.ofAdd (3, 0)] s ∨
    x = ![1, Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (2, 0),
        Multiplicative.ofAdd (3, 0)] s * c4c2Z2 := by decide

private theorem c4c2_gen_eq (a : ZMod 4) (b : ZMod 2) :
    Multiplicative.ofAdd (a, b) =
      (Multiplicative.ofAdd (1, 0) : C4C2) ^ a.val *
        (Multiplicative.ofAdd (0, 1) : C4C2) ^ b.val := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Counterexample showing Lemma `lem:C4C2` equation `(16)` (`main.tex:938–945`) fails at `p = 2`
(in addition to writing `p` instead of `p^d` and violating the `p ≠ r` condition of `def:Q-exact`):
for `F = C_4 × C_2` and `p = 2, d = 1`, `|\boldQexact(F, 2; 2-stretched)| = |\boldQexact(F, 2)|`
is strictly larger than `|\boldO(F, 2, z_1)| + |\boldO(F, 2, z_2)| - 1`. -/
theorem errata_lem_C4C2_stretched_p2_counterexample :
    Nat.card (QExactStretched C4C2 2 1 2) = Nat.card (QExact C4C2 2 1) ∧
    Nat.card (QExactStretched C4C2 2 1 2) + 1 ≠
      Nat.card (OOrbits C4C2 2 1 2 c4c2Z1 c4c2_z1_mem) +
        Nat.card (OOrbits C4C2 2 1 2 c4c2Z2 c4c2_z2_mem) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ho1 : Nat.card (OOrbits C4C2 2 1 2 c4c2Z1 c4c2_z1_mem) ≤ 2 ^ 24 :=
    natCard_oorbits_c4c2_le c4c2Z1 c4c2_z1_mem _ c4c2_cov_z1
  have ho2 : Nat.card (OOrbits C4C2 2 1 2 c4c2Z2 c4c2_z2_mem) ≤ 2 ^ 24 :=
    natCard_oorbits_c4c2_le c4c2Z2 c4c2_z2_mem _ c4c2_cov_z2
  have hst_eq : Nat.card (QExactStretched C4C2 2 1 2) = Nat.card (QExact C4C2 2 1) := by
    refine Nat.card_congr
      { toFun := fun c ↦ ⟨c.1, c.2.1⟩
        invFun := fun c ↦ ⟨c.1, by
          have hc := c.2
          rw [← LoopIsoClass.of_rep c.1, mem_qExactStretched_of_iff]
          refine ⟨by rwa [LoopIsoClass.of_rep], fun h1 ↦ ?_⟩
          rw [← LoopIsoClass.of_rep c.1, mem_QExact_of_iff] at hc
          have hcard : Nat.card (Loop.centerTorsionSet c.1.rep 2) = 1 := by
            rw [h1, natCard_set_eq_toFinset_card, Set.toFinite_toFinset, Set.toFinset_singleton,
              Finset.card_singleton]
          rw [Loop.natCard_centerTorsionSet_eq] at hcard
          have := hc.1; rw [isPExact_def] at this; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let OrbitQ := MulAction.orbitRel.Quotient (AutStar C4C2 (Fin 1 → ZMod 2))ᵐᵒᵖ
    (NormCocycle C4C2 (Fin 1 → ZMod 2))
  let _ : Finite OrbitQ := Quotient.finite _
  let _ : Finite (AutStar C4C2 (Fin 1 → ZMod 2))ᵐᵒᵖ :=
    Finite.of_equiv _ MulOpposite.opEquiv
  let φ : (AutStar C4C2 (Fin 1 → ZMod 2))ᵐᵒᵖ × OrbitQ → NormCocycle C4C2 (Fin 1 → ZMod 2) :=
    fun p ↦ p.1 • Quotient.out p.2
  have hφ_surj : Function.Surjective φ := fun θ ↦ by
    have hmk : Quotient.mk'' (Quotient.out (Quotient.mk'' θ : OrbitQ)) = Quotient.mk'' θ :=
      Quotient.out_eq (Quotient.mk'' θ)
    rw [Quotient.eq] at hmk
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hmk
    have hg' : g • θ = Quotient.out (Quotient.mk'' θ : OrbitQ) := hg
    refine ⟨⟨g⁻¹, Quotient.mk'' θ⟩, ?_⟩
    change g⁻¹ • Quotient.out (Quotient.mk'' θ : OrbitQ) = θ
    rw [← hg', inv_smul_smul]
  have hle_norm : Nat.card (NormCocycle C4C2 (Fin 1 → ZMod 2)) ≤
      Nat.card ((AutStar C4C2 (Fin 1 → ZMod 2))ᵐᵒᵖ × OrbitQ) :=
    Nat.card_le_card_of_injective _ (Function.injective_surjInv hφ_surj)
  have hcard_norm : Nat.card (NormCocycle C4C2 (Fin 1 → ZMod 2)) = 2 ^ 49 := by
    rw [Nat.card_eq_fintype_card, NormCocycle.fintypeCard]
    have hF : Fintype.card C4C2 = 8 := by decide
    have hA : Fintype.card (Fin 1 → ZMod 2) = 2 := by decide
    rw [hF, hA]; norm_num
  let enc : AutStar C4C2 (Fin 1 → ZMod 2) →
      (C4C2 × C4C2) × (Fin 1 → ZMod 2) × (C4C2 → Fin 1 → ZMod 2) := fun g ↦
    ((g.alpha (Multiplicative.ofAdd (1, 0)), g.alpha (Multiplicative.ofAdd (0, 1))),
      g.beta (fun _ ↦ 1), fun x ↦ g.tau x)
  have henc_inj : Function.Injective enc := fun g₁ g₂ h ↦ by
    have ha1 : g₁.alpha (Multiplicative.ofAdd (1, 0)) = g₂.alpha (Multiplicative.ofAdd (1, 0)) :=
      congrArg (Prod.fst ∘ Prod.fst) h
    have ha2 : g₁.alpha (Multiplicative.ofAdd (0, 1)) = g₂.alpha (Multiplicative.ofAdd (0, 1)) :=
      congrArg (Prod.snd ∘ Prod.fst) h
    have hb1 : g₁.beta (fun _ ↦ 1) = g₂.beta (fun _ ↦ 1) := congrArg (Prod.fst ∘ Prod.snd) h
    have htau : ∀ x : C4C2, g₁.tau x = g₂.tau x := congrFun (congrArg (Prod.snd ∘ Prod.snd) h)
    refine AutStar.ext (MulEquiv.ext fun x ↦ ?_) (AddEquiv.ext fun v ↦ ?_) (MapZero.ext htau)
    · rcases hx : Multiplicative.toAdd x with ⟨a, b⟩
      have hx' : x = Multiplicative.ofAdd (a, b) := by rw [← hx, ofAdd_toAdd]
      rw [hx', c4c2_gen_eq a b, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, ha1, ha2]
    · have hv0 : v 0 = 0 ∨ v 0 = 1 := zmod2_eq_zero_or_one (v 0)
      have hv : v = 0 ∨ v = fun _ ↦ 1 := by
        rcases hv0 with h0 | h1
        · left; ext j; fin_cases j; exact h0
        · right; ext j; fin_cases j; exact h1
      rcases hv with rfl | rfl
      · simp
      · exact hb1
  have hle_aut : Nat.card (AutStar C4C2 (Fin 1 → ZMod 2)) ≤ 2 ^ 15 := by
    have h1 := Nat.card_le_card_of_injective enc henc_inj
    have h2 : Nat.card ((C4C2 × C4C2) × (Fin 1 → ZMod 2) × (C4C2 → Fin 1 → ZMod 2)) =
        2 ^ 15 := by
      have hC4C2 : Nat.card C4C2 = 8 := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
      rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
        Nat.card_zmod, Nat.card_fin, hC4C2]
      norm_num
    exact h1.trans h2.le
  have hle_prod : Nat.card ((AutStar C4C2 (Fin 1 → ZMod 2))ᵐᵒᵖ × OrbitQ) ≤
      2 ^ 15 * Nat.card (QClassPrimePow C4C2 2 1) := by
    rw [Nat.card_prod, Nat.card_congr MulOpposite.opEquiv.symm,
      Nat.card_congr (qClassPrimePowEquivOrbits C4C2 2 1)]
    exact Nat.mul_le_mul_right _ hle_aut
  have hcard_q_ge : 2 ^ 34 ≤ Nat.card (QClassPrimePow C4C2 2 1) := by
    have hcomb := hcard_norm ▸ (hle_norm.trans hle_prod)
    nlinarith
  have hpart := natCard_qExact_add_qNonexact_eq C4C2 2 1
  have hnon := lem_C4C2_nonexact c4c2Z1 c4c2Z2 c4c2_quotient_z1 c4c2_quotient_z2 1
  rw [hst_eq]
  refine ⟨rfl, ?_⟩
  omega

/-! ### 5. Cyclic-Center Order-24 Counterexamples (`main.tex:1025–1046`) -/

private def c3ZMod8Cocycle : NormCocycle C3 (ZMod 8) where
  toFun p := if p = (c3One, c3Two) then 1 else 0
  map_one_left' x := by
    have h : (1, x) ≠ (c3One, c3Two) := fun h ↦ c3One_ne_one (congrArg Prod.fst h).symm
    simp only [h, ↓reduceIte]
  map_one_right' x := by
    have h : (x, 1) ≠ (c3One, c3Two) := fun h ↦ c3Two_ne_one (congrArg Prod.snd h).symm
    simp only [h, ↓reduceIte]

/-- Counterexample to the literal statement of Theorem `thm:large-center-24` and Table 2 Row 7
(`main.tex` lines 1025–1046): `L = X(C_3, ZMod 8, θ)` with
`θ(1, 2) = 1` and `0` elsewhere is a centrally nilpotent loop of order `24` with cyclic center
`C_8` (`|Z(L)| = 8 ≥ 3`), yet `[L] ∉ \NPL(24, 8) ∪ \NPL(24, 4) ∪ \NPL(24, 3)`. -/
theorem errata_thm_large_center_24_cyclic_c8_counterexample :
    ∃ (L : Type) (_ : Loop L) (_ : Finite L) (h24 : Nat.card L = 24),
      Loop.IsCentrallyNilpotent L ∧
      Nat.card (Loop.center L) = 8 ∧
      Nonempty (let _ := Loop.centerGroup L; Loop.center L ≃* Multiplicative (ZMod 8)) ∧
      LoopIsoClass.of L h24 ∉
        NPLPrimePow 24 2 3 ∪ NPLPrimePow 24 2 2 ∪ NPLPrimePow 24 3 1 ∧
      Nat.card ↥(NPLPrimePow 24 2 3 ∪ NPLPrimePow 24 2 2 ∪ NPLPrimePow 24 3 1) <
        Nat.card { c : LoopIsoClass 24 // c ∈ NPL 24 ∧ 3 ≤ Nat.card (Loop.center c.rep) } := by
  classical
  let L := CartesianLoop c3ZMod8Cocycle
  have h24 : Nat.card L = 24 := by
    rw [CartesianLoop.natCard, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]
  have hnil : Loop.IsCentrallyNilpotent L := cartesianLoop_isCentrallyNilpotent c3ZMod8Cocycle
  have hcenter : ∀ p : L, p ∈ Loop.center L ↔ p.fst = 1 := fun p ↦ by
    refine ⟨fun hp ↦ ?_, fun hf ↦ by
      rw [← CartesianLoop.eta p, hf]; exact CartesianLoop.inl_mem_center _ p.snd⟩
    rw [← CartesianLoop.eta p, CartesianLoop.mem_center_iff] at hp
    have hne : (c3Two, c3One) ≠ (c3One, c3Two) := fun h ↦ c3One_ne_c3Two (congrArg Prod.fst h).symm
    rcases c3_cases p.fst with h | h | h
    · exact h
    · have h12 := hp.2.1 c3Two; rw [h] at h12
      change (if (c3One, c3Two) = (c3One, c3Two) then (1 : ZMod 8) else 0) =
        (if (c3Two, c3One) = (c3One, c3Two) then 1 else 0) at h12
      simp only [↓reduceIte, hne] at h12; exact absurd h12 (by decide)
    · have h21 := hp.2.1 c3One; rw [h] at h21
      change (if (c3Two, c3One) = (c3One, c3Two) then (1 : ZMod 8) else 0) =
        (if (c3One, c3Two) = (c3One, c3Two) then 1 else 0) at h21
      simp only [↓reduceIte, hne] at h21; exact absurd h21.symm (by decide)
  let _ := Loop.centerGroup L
  let eZ : Loop.center L ≃* Multiplicative (ZMod 8) :=
    { toFun := fun x ↦ Multiplicative.ofAdd x.1.snd
      invFun := fun a ↦ ⟨CartesianLoop.mk 1 (Multiplicative.toAdd a),
        CartesianLoop.inl_mem_center c3ZMod8Cocycle _⟩
      left_inv := fun x ↦ Subtype.ext (CartesianLoop.ext ((hcenter x.1).mp x.2).symm rfl)
      right_inv := fun _ ↦ by simp
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective <| by
        change (x.1 * y.1).snd =
          Multiplicative.toAdd (Multiplicative.ofAdd x.1.snd * Multiplicative.ofAdd y.1.snd)
        rw [CartesianLoop.mul_snd, (hcenter x.1).mp x.2, c3ZMod8Cocycle.map_one_left, add_zero,
          toAdd_mul, toAdd_ofAdd, toAdd_ofAdd] }
  have hcardZ : Nat.card (Loop.center L) = 8 := by
    rw [Nat.card_congr eZ.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcardZ2 : Nat.card (Loop.centerTorsion L 2) = 2 := by
    rw [natCard_centerTorsion_of_centerEquiv eZ 2]; decide
  have hcardZ3 : Nat.card (Loop.centerTorsion L 3) = 1 := by
    rw [natCard_centerTorsion_of_centerEquiv eZ 3]; decide
  have hnot_mem : LoopIsoClass.of L h24 ∉
      NPLPrimePow 24 2 3 ∪ NPLPrimePow 24 2 2 ∪ NPLPrimePow 24 3 1 := by
    rintro ((h | h) | h) <;> rw [mem_NPLPrimePow_of_iff] at h <;> rw [isPExact_def] at h <;> omega
  let U : Set (LoopIsoClass 24) := NPLPrimePow 24 2 3 ∪ NPLPrimePow 24 2 2 ∪ NPLPrimePow 24 3 1
  let B : Set (LoopIsoClass 24) := { c | c ∈ NPL 24 ∧ 3 ≤ Nat.card (Loop.center c.rep) }
  have hsub : U ⊆ B := fun c hc ↦ by
    change c ∈ NPLPrimePow 24 2 3 ∪ NPLPrimePow 24 2 2 ∪ NPLPrimePow 24 3 1 at hc
    rw [← npl_24_center_ge_three_not_cyclic2_eq_union] at hc; exact ⟨hc.1, hc.2.1⟩
  have hL_in_B : LoopIsoClass.of L h24 ∈ B := by
    refine ⟨by rw [mem_NPL_of_iff]; exact hnil, ?_⟩
    obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff (LoopIsoClass.of L h24) h24).mpr rfl
    let _ := Loop.centerGroup (LoopIsoClass.of L h24).rep
    rw [Nat.card_congr (Loop.centerGroupEquiv e).toEquiv, hcardZ]; decide
  have hlt : Nat.card U < Nat.card B := by
    rw [natCard_set_eq_toFinset_card U, natCard_set_eq_toFinset_card B]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun c hc ↦
      (Set.Finite.mem_toFinset _).mpr (hsub ((Set.Finite.mem_toFinset _).mp hc)), fun heq ↦
        hnot_mem ((Set.Finite.mem_toFinset _).mp (heq ▸ (Set.Finite.mem_toFinset _).mpr hL_in_B))⟩)
  exact ⟨L, inferInstance, inferInstance, h24, hnil, hcardZ, ⟨eZ⟩, hnot_mem, hlt⟩

private def c6ZMod4Cocycle : NormCocycle (Multiplicative (ZMod 6)) (ZMod 4) where
  toFun p :=
    if p.1 = 1 ∨ p.2 = 1 then 0
    else if (Multiplicative.toAdd p.1).val < (Multiplicative.toAdd p.2).val then 1 else 0
  map_one_left' _ := by simp only [true_or, ↓reduceIte]
  map_one_right' _ := by simp only [or_true, ↓reduceIte]

private theorem c6ZMod4Cocycle_comm_iff (x : Multiplicative (ZMod 6)) :
    (∀ y, c6ZMod4Cocycle (x, y) = c6ZMod4Cocycle (y, x)) ↔ x = 1 := by
  constructor
  · intro h
    have hx : ∀ a : ZMod 6,
        (∀ y : Multiplicative (ZMod 6),
          c6ZMod4Cocycle (Multiplicative.ofAdd a, y) =
            c6ZMod4Cocycle (y, Multiplicative.ofAdd a)) →
        Multiplicative.ofAdd a = (1 : Multiplicative (ZMod 6)) := by
      intro a ha
      fin_cases a
      · rfl
      · exact absurd (ha (Multiplicative.ofAdd 2)) (by decide)
      · exact absurd (ha (Multiplicative.ofAdd 1)) (by decide)
      · exact absurd (ha (Multiplicative.ofAdd 1)) (by decide)
      · exact absurd (ha (Multiplicative.ofAdd 1)) (by decide)
      · exact absurd (ha (Multiplicative.ofAdd 1)) (by decide)
    have h' : ∀ y, c6ZMod4Cocycle (Multiplicative.ofAdd (Multiplicative.toAdd x), y) =
        c6ZMod4Cocycle (y, Multiplicative.ofAdd (Multiplicative.toAdd x)) := by
      simpa using h
    simpa using hx (Multiplicative.toAdd x) h'
  · rintro rfl y
    rw [c6ZMod4Cocycle.map_one_left, c6ZMod4Cocycle.map_one_right]

/-- Second counterexample to `thm:large-center-24` and Table 2 Row 7 (`main.tex:1025–1046`):
`L = X(C_6, ZMod 4, θ)` is a centrally nilpotent loop of order `24` with cyclic center `C_4`
(`|Z(L)| = 4 ≥ 3`), yet `[L] ∉ \NPL(24, 8) ∪ \NPL(24, 4) ∪ \NPL(24, 3)`. -/
theorem errata_thm_large_center_24_cyclic_c4_counterexample :
    ∃ (L : Type) (_ : Loop L) (_ : Finite L) (h24 : Nat.card L = 24),
      Loop.IsCentrallyNilpotent L ∧
      Nat.card (Loop.center L) = 4 ∧
      Nonempty (let _ := Loop.centerGroup L; Loop.center L ≃* Multiplicative (ZMod 4)) ∧
      LoopIsoClass.of L h24 ∉
        NPLPrimePow 24 2 3 ∪ NPLPrimePow 24 2 2 ∪ NPLPrimePow 24 3 1 := by
  let L := CartesianLoop c6ZMod4Cocycle
  have h24 : Nat.card L = 24 := by
    rw [CartesianLoop.natCard, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]
  have hnil : Loop.IsCentrallyNilpotent L := cartesianLoop_isCentrallyNilpotent c6ZMod4Cocycle
  have hcenter : ∀ p : L, p ∈ Loop.center L ↔ p.fst = 1 := fun p ↦ by
    refine ⟨fun hp ↦ ?_, fun hf ↦ by
      rw [← CartesianLoop.eta p, hf]; exact CartesianLoop.inl_mem_center _ p.snd⟩
    rw [← CartesianLoop.eta p, CartesianLoop.mem_center_iff] at hp
    exact (c6ZMod4Cocycle_comm_iff p.fst).mp hp.2.1
  let _ := Loop.centerGroup L
  let eZ : Loop.center L ≃* Multiplicative (ZMod 4) :=
    { toFun := fun x ↦ Multiplicative.ofAdd x.1.snd
      invFun := fun a ↦ ⟨CartesianLoop.mk 1 (Multiplicative.toAdd a),
        CartesianLoop.inl_mem_center c6ZMod4Cocycle _⟩
      left_inv := fun x ↦ Subtype.ext (CartesianLoop.ext ((hcenter x.1).mp x.2).symm rfl)
      right_inv := fun _ ↦ by simp
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective <| by
        change (x.1 * y.1).snd =
          Multiplicative.toAdd (Multiplicative.ofAdd x.1.snd * Multiplicative.ofAdd y.1.snd)
        rw [CartesianLoop.mul_snd, (hcenter x.1).mp x.2, c6ZMod4Cocycle.map_one_left, add_zero,
          toAdd_mul, toAdd_ofAdd, toAdd_ofAdd] }
  have hcardZ : Nat.card (Loop.center L) = 4 := by
    rw [Nat.card_congr eZ.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcardZ2 : Nat.card (Loop.centerTorsion L 2) = 2 := by
    rw [natCard_centerTorsion_of_centerEquiv eZ 2]; decide
  have hcardZ3 : Nat.card (Loop.centerTorsion L 3) = 1 := by
    rw [natCard_centerTorsion_of_centerEquiv eZ 3]; decide
  have hnot_mem : LoopIsoClass.of L h24 ∉
      NPLPrimePow 24 2 3 ∪ NPLPrimePow 24 2 2 ∪ NPLPrimePow 24 3 1 := by
    rintro ((h | h) | h) <;> rw [mem_NPLPrimePow_of_iff] at h <;> rw [isPExact_def] at h <;> omega
  exact ⟨L, inferInstance, inferInstance, h24, hnil, hcardZ, ⟨eZ⟩, hnot_mem⟩

/-! ### 6. Appendix A Untwisted Translation Vector `b_{ij}` (`main.tex:1118`) -/

section AppACounterexample

open scoped Matrix

private theorem c3InvAut_symm_c3One : c3InvAut.symm c3One = c3Two := by decide
private theorem c3_buntw_val :
    c3TauNonSolv (c3One * c3One) 0 - c3TauNonSolv c3One 0 - c3TauNonSolv c3One 0 = 0 := by decide
private theorem c3_btrue_val :
    c3TauNonSolv (c3Two * c3Two) 0 - c3TauNonSolv c3Two 0 - c3TauNonSolv c3Two 0 = 1 := by decide

private theorem c3_card_sub_pos : 0 < Fintype.card (Multiplicative (ZMod 3)) - 1 := by
  rw [show Fintype.card (Multiplicative (ZMod 3)) = 3 from by simp]; decide
private theorem c3_nonOneElem_zero :
    nonOneElem c3Equiv ⟨0, c3_card_sub_pos⟩ = c3One := by decide

/-- Counterexample showing that the untwisted Appendix A formula `b_{ij} = \partial\tau(x_i, x_j)`
(`main.tex:1118`, omitting `\alpha^{-1}`) disagrees with the affine action
`\mathbf{t}' = \mathbf{t}\mathbf{A} + \mathbf{b}` for `g₁ = (c3InvAut, 0, c3TauNonSolv)` on
`C_3` over `ZMod 2`. -/
theorem errata_appA_untwisted_b_counterexample :
    let g₁ : AutStar (Multiplicative (ZMod 3)) (Fin 1 → ZMod 2) := ⟨c3InvAut, 0, c3TauNonSolv⟩
    let bUntwisted :=
      cocycleCoordEquiv c3Equiv c3Equiv_zero 2 1
        (coboundaryMap (Multiplicative (ZMod 3)) (Fin 1 → ZMod 2) g₁.tau)
    bUntwisted ≠ transVec c3Equiv c3Equiv_zero 2 1 g₁ ∧
    cocycleCoordEquiv c3Equiv c3Equiv_zero 2 1 (AutStar.actCocycle g₁ 0) ≠
      cocycleCoordEquiv c3Equiv c3Equiv_zero 2 1 0 ᵥ*
        linMatrix c3Equiv c3Equiv_zero 2 1 g₁.alpha g₁.beta + bUntwisted := by
  intro g₁ bUntwisted
  let i0 : Fin (Fintype.card (Multiplicative (ZMod 3)) - 1) := ⟨0, c3_card_sub_pos⟩
  let t₀ := coordIndexEquiv (Fintype.card C3 - 1) 1 ((i0, i0), 0)
  have h0 : nonOneElem c3Equiv i0 = c3One := c3_nonOneElem_zero
  have hb_untw : bUntwisted t₀ = 0 := by
    dsimp only [bUntwisted, t₀]
    rw [cocycleCoordEquiv_apply_coord, coboundaryMap_apply, Pi.sub_apply, Pi.sub_apply, h0]
    exact c3_buntw_val
  have hb_true : transVec c3Equiv c3Equiv_zero 2 1 g₁ t₀ = 1 := by
    dsimp only [t₀]
    rw [transVec_apply_coord, coboundaryMap_apply, Pi.sub_apply, Pi.sub_apply, h0]
    have hinv : g₁.alpha.symm c3One = c3Two := c3InvAut_symm_c3One
    rw [hinv]
    exact c3_btrue_val
  have hne : bUntwisted ≠ transVec c3Equiv c3Equiv_zero 2 1 g₁ := fun h ↦ by
    have ht := congrFun h t₀
    rw [hb_untw, hb_true] at ht
    exact (by decide : (0 : ZMod 2) ≠ 1) ht
  refine ⟨hne, fun h ↦ ?_⟩
  rw [map_zero, Matrix.zero_vecMul, zero_add, ← transVec_eq_actCocycle_zero] at h
  exact hne h.symm

end AppACounterexample

/-! ### 7. Literal `p`-Tameness Filter in `TS` / `TSStretched` (`main.tex:955–961, 989–1037`) -/

section TSLiteralPTame

private theorem natCard_centerTorsion_zmod (n p : ℕ) [NeZero n] :
    Nat.card (Loop.centerTorsion (Multiplicative (ZMod n)) p) =
      (Finset.univ.filter fun q : ZMod n ↦ p • q = 0).card := by
  let _ := Loop.centerGroup (Multiplicative (ZMod n))
  let e : Loop.center (Multiplicative (ZMod n)) ≃* Multiplicative (ZMod n) :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, by
        rw [Loop.center_group_eq, SetLike.mem_coe, Subgroup.center_eq_top]
        exact Subgroup.mem_top _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact natCard_centerTorsion_of_centerEquiv e p

private theorem zmod_mem_centerTorsionSet_iff {n p : ℕ}
    (x : Multiplicative (ZMod n)) :
    x ∈ Loop.centerTorsionSet (Multiplicative (ZMod n)) p ↔ p • Multiplicative.toAdd x = 0 := by
  rw [Loop.mem_centerTorsionSet_iff, powLeft_eq_pow_of_group]
  constructor
  · intro ⟨_, h⟩
    simpa [toAdd_pow] using congrArg Multiplicative.toAdd h
  · intro h
    refine ⟨by rw [Loop.center_group_eq, SetLike.mem_coe, Subgroup.center_eq_top]
               exact Subgroup.mem_top _,
      Multiplicative.toAdd.injective (by simpa [toAdd_pow] using h)⟩

private theorem not_isPTameStretched_of_card_centerTorsion_eq_of_nontrivial
    {F : Type*} [Loop F] [Finite F] {p r : ℕ} [Fact p.Prime] [Fact r.Prime] (hpr : p ≠ r)
    (hcardZp : Nat.card (Loop.centerTorsion F p) = p)
    {z : F} (hz : z ∈ Loop.centerTorsionSet F p) (hz1 : z ≠ 1)
    {w : F} (hw : w ∈ Loop.centerTorsionSet F r) (hw1 : w ≠ 1) :
    ¬ IsPTameStretched F p := by
  classical
  intro hst
  have heq := hst r 1 Fact.out hpr (le_refl 1) z hz hz1
  let eSt := qExactStretchedEquivOrbits F r 1 p hpr.symm
  rw [Nat.card_congr eSt] at heq
  let SubOrbits := {o : MulAction.orbitRel.Quotient (AutStar F (Fin 1 → ZMod r))ᵐᵒᵖ
      (NormCocycle F (Fin 1 → ZMod r)) //
      (qClassPrimePowEquivOrbits F r 1).symm o ∉ QNonexact F r 1 ∧
      orbitMeetsRestrictedCocycles r 1 p o}
  let liftPred : ∀ x : SubOrbits, ∃ μ : NormCocycle F (Fin 1 → ZMod r),
      μ ∈ restrictedCocycles F r 1 p z ∧ Quotient.mk'' μ = x.1 := fun ⟨o, _, ho⟩ ↦ by
    induction o using Quotient.ind with | _ θ =>
    rw [orbitMeetsRestrictedCocycles_mk] at ho
    rcases ho with ⟨z', hz', hz'1, hθ⟩
    have hzp := zpowers_eq_of_card_centerTorsion_eq_prime hcardZp hz' hz'1 hz hz1
    rw [← restrictedCocycles_eq_of_zpowers_eq_of_ne hpr.symm hz'.1 hz.1 hzp]
    exact ⟨θ, hθ, rfl⟩
  let f : SubOrbits → OOrbits F r 1 p z hz := fun x ↦
    OOrbits.mk ⟨Classical.choose (liftPred x), (Classical.choose_spec (liftPred x)).1⟩
  let j := oorbitsToOrbits F r 1 p z hz
  have hf_inj : Function.Injective f := fun x₁ x₂ hx ↦ by
    apply Subtype.ext
    have h1 := congrArg j hx
    have hspec : ∀ x, j (f x) = x.1 := fun x ↦ by
      dsimp only [j, f]; rw [oorbitsToOrbits_mk]
      exact (Classical.choose_spec (liftPred x)).2
    rwa [hspec x₁, hspec x₂] at h1
  let _ : Fintype SubOrbits := Fintype.ofFinite _
  let _ : Fintype (OOrbits F r 1 p z hz) := Fintype.ofFinite _
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by simpa [Nat.card_eq_fintype_card] using heq⟩
  let o0 : OOrbits F r 1 p z hz := OOrbits.mk (0 : restrictedCocycles F r 1 p z)
  obtain ⟨⟨o, hnot, ho⟩, ho0⟩ := hbij.2 o0
  have ho_eq : o = Quotient.mk'' (0 : NormCocycle F (Fin 1 → ZMod r)) := by
    have h1 := congrArg j ho0
    have hspec : j (f ⟨o, hnot, ho⟩) = o := by
      dsimp only [j, f]; rw [oorbitsToOrbits_mk]
      exact (Classical.choose_spec (liftPred ⟨o, hnot, ho⟩)).2
    rw [hspec] at h1
    exact h1.trans (oorbitsToOrbits_mk F r 1 p z hz 0)
  rw [ho_eq] at hnot
  apply hnot
  rw [mem_qNonexact_symm_mk_iff]
  exact ⟨w, hw, hw1, Submodule.zero_mem _⟩

private theorem not_isPTame_of_mulEquiv_zmod {F : Type*} [Loop F] [Finite F]
    {n p r : ℕ} [Fact p.Prime] [Fact r.Prime] (hpr : p ≠ r)
    (e : F ≃* Multiplicative (ZMod n))
    (hcardZp : Nat.card (Loop.centerTorsion (Multiplicative (ZMod n)) p) = p)
    {z w : Multiplicative (ZMod n)}
    (hz : z ∈ Loop.centerTorsionSet (Multiplicative (ZMod n)) p) (hz1 : z ≠ 1)
    (hw : w ∈ Loop.centerTorsionSet (Multiplicative (ZMod n)) r) (hw1 : w ≠ 1) :
    ¬ IsPTame F p := by
  intro ht
  have hcard' : Nat.card (Loop.centerTorsion F p) = p := by
    rw [Nat.card_congr (Loop.centerTorsionEquiv e p).toEquiv]; exact hcardZp
  have hz' : e.symm z ∈ Loop.centerTorsionSet F p :=
    (Loop.map_mem_centerTorsionSet_iff e.symm p z).mpr hz
  have hz'1 : e.symm z ≠ 1 := fun h ↦ hz1 (e.symm.injective (h.trans (map_one e.symm).symm))
  have hw' : e.symm w ∈ Loop.centerTorsionSet F r :=
    (Loop.map_mem_centerTorsionSet_iff e.symm r w).mpr hw
  have hw'1 : e.symm w ≠ 1 := fun h ↦ hw1 (e.symm.injective (h.trans (map_one e.symm).symm))
  exact not_isPTameStretched_of_card_centerTorsion_eq_of_nontrivial hpr hcard' hz' hz'1 hw' hw'1
    ht.2

private theorem qExact_pos_of_mem {F L : Type*} [Loop F] [Loop L] [Finite L]
    (p d : ℕ) (h : Nat.card L = Nat.card F * p ^ d) (hmem : LoopIsoClass.of L h ∈ QExact F p d) :
    0 < Nat.card (QExact F p d) := by
  classical
  have : Nonempty (QExact F p d) := ⟨⟨LoopIsoClass.of L h, hmem⟩⟩
  exact Nat.card_pos

private theorem card_qExact_zmod12_pos :
    0 < Nat.card (QExact (Multiplicative (ZMod 6)) 2 1) := by
  let L := Multiplicative (ZMod 12)
  let hN := Loop.isNormalSubloop_centerTorsionSet L 2
  have hcard12 : Nat.card L = Nat.card (Multiplicative (ZMod 6)) * 2 ^ 1 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod]
    norm_num
  refine qExact_pos_of_mem 2 1 hcard12 ((mem_QExact_of_iff 2 1 L hcard12).mpr ⟨?_, ?_⟩)
  · rw [isPExact_def, natCard_centerTorsion_zmod]; decide
  · let π : L →* Multiplicative (ZMod 6) :=
      { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x).val : ZMod 6)
        map_one' := rfl
        map_mul' := fun x y ↦ by
          rcases hx : Multiplicative.toAdd x with a
          rcases hy : Multiplicative.toAdd y with b
          have h := (by decide : ∀ (u v : ZMod 12),
            (((u + v).val : ℕ) : ZMod 6) = (u.val : ZMod 6) + (v.val : ZMod 6)) a b
          rw [toAdd_mul, hx, hy, h]; rfl }
    have hvan : ∀ x ∈ Loop.centerTorsionSet L 2, π x = 1 := fun x hx ↦ by
      rw [zmod_mem_centerTorsionSet_iff] at hx
      revert x hx; decide
    refine ⟨MulEquiv.ofBijective (Loop.Quotient.lift hN π hvan) ⟨?_, ?_⟩⟩
    · rw [Loop.Quotient.lift_injective_iff]
      intro x hx
      rw [zmod_mem_centerTorsionSet_iff]
      revert x hx; decide
    · intro y
      refine ⟨Loop.Quotient.mk' hN (Multiplicative.ofAdd (Multiplicative.toAdd y).val), ?_⟩
      rw [Loop.Quotient.lift_mk']
      apply Multiplicative.toAdd.injective
      change (((Multiplicative.toAdd y).val : ZMod 12).val : ZMod 6) = Multiplicative.toAdd y
      generalize Multiplicative.toAdd y = a; revert a; decide

private theorem card_qExact_zmod20_pos :
    0 < Nat.card (QExact (Multiplicative (ZMod 10)) 2 1) := by
  let L := Multiplicative (ZMod 20)
  let hN := Loop.isNormalSubloop_centerTorsionSet L 2
  have hcard20 : Nat.card L = Nat.card (Multiplicative (ZMod 10)) * 2 ^ 1 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod]
    norm_num
  refine qExact_pos_of_mem 2 1 hcard20 ((mem_QExact_of_iff 2 1 L hcard20).mpr ⟨?_, ?_⟩)
  · rw [isPExact_def, natCard_centerTorsion_zmod]; decide
  · let π : L →* Multiplicative (ZMod 10) :=
      { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x).val : ZMod 10)
        map_one' := rfl
        map_mul' := fun x y ↦ by
          rcases hx : Multiplicative.toAdd x with a
          rcases hy : Multiplicative.toAdd y with b
          have h := (by decide : ∀ (u v : ZMod 20),
            (((u + v).val : ℕ) : ZMod 10) = (u.val : ZMod 10) + (v.val : ZMod 10)) a b
          rw [toAdd_mul, hx, hy, h]; rfl }
    have hvan : ∀ x ∈ Loop.centerTorsionSet L 2, π x = 1 := fun x hx ↦ by
      rw [zmod_mem_centerTorsionSet_iff] at hx
      revert x hx; decide
    refine ⟨MulEquiv.ofBijective (Loop.Quotient.lift hN π hvan) ⟨?_, ?_⟩⟩
    · rw [Loop.Quotient.lift_injective_iff]
      intro x hx
      rw [zmod_mem_centerTorsionSet_iff]
      revert x hx; decide
    · intro y
      refine ⟨Loop.Quotient.mk' hN (Multiplicative.ofAdd (Multiplicative.toAdd y).val), ?_⟩
      rw [Loop.Quotient.lift_mk']
      apply Multiplicative.toAdd.injective
      change (((Multiplicative.toAdd y).val : ZMod 20).val : ZMod 10) = Multiplicative.toAdd y
      generalize Multiplicative.toAdd y = a; revert a; decide

private theorem card_qExact_zmod24_pos :
    0 < Nat.card (QExact (Multiplicative (ZMod 6)) 2 2) := by
  let L := Multiplicative (ZMod 2 × ZMod 12)
  let hN := Loop.isNormalSubloop_centerTorsionSet L 2
  have hcard24 : Nat.card L = Nat.card (Multiplicative (ZMod 6)) * 2 ^ 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    norm_num
  refine qExact_pos_of_mem 2 2 hcard24 ((mem_QExact_of_iff 2 2 L hcard24).mpr ⟨?_, ?_⟩)
  · rw [isPExact_def]
    let _ := Loop.centerGroup L
    let e : Loop.center L ≃* L :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, by
          rw [Loop.center_group_eq, SetLike.mem_coe, Subgroup.center_eq_top]
          exact Subgroup.mem_top _⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    rw [natCard_centerTorsion_of_centerEquiv e 2]; decide
  · let π : L →* Multiplicative (ZMod 6) :=
      { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x).2.val : ZMod 6)
        map_one' := rfl
        map_mul' := fun x y ↦ by
          rcases hx : Multiplicative.toAdd x with ⟨a1, b1⟩
          rcases hy : Multiplicative.toAdd y with ⟨a2, b2⟩
          have h := (by decide : ∀ (u v : ZMod 12),
            (((u + v).val : ℕ) : ZMod 6) = (u.val : ZMod 6) + (v.val : ZMod 6)) b1 b2
          rw [toAdd_mul, hx, hy]
          dsimp only [Prod.snd_add]
          rw [h]; rfl }
    have hmem : ∀ x : L, x ∈ Loop.centerTorsionSet L 2 ↔
        (2 : ℕ) • Multiplicative.toAdd x = 0 := fun x ↦ by
      rw [Loop.mem_centerTorsionSet_iff, powLeft_eq_pow_of_group]
      constructor
      · intro ⟨_, h⟩
        rw [← toAdd_pow, h, toAdd_one]
      · intro h
        refine ⟨by rw [Loop.center_group_eq, SetLike.mem_coe, Subgroup.center_eq_top]
                   exact Subgroup.mem_top _,
          Multiplicative.toAdd.injective (by rw [toAdd_pow, h, toAdd_one])⟩
    have hvan : ∀ x ∈ Loop.centerTorsionSet L 2, π x = 1 := fun x hx ↦ by
      rw [hmem] at hx; revert x hx; decide
    refine ⟨MulEquiv.ofBijective (Loop.Quotient.lift hN π hvan) ⟨?_, ?_⟩⟩
    · rw [Loop.Quotient.lift_injective_iff]
      intro x hx; rw [hmem]; revert x hx; decide
    · intro y
      refine ⟨Loop.Quotient.mk' hN (Multiplicative.ofAdd (0, (Multiplicative.toAdd y).val)), ?_⟩
      rw [Loop.Quotient.lift_mk']
      apply Multiplicative.toAdd.injective
      change (((Multiplicative.toAdd y).val : ZMod 12).val : ZMod 6) = Multiplicative.toAdd y
      generalize Multiplicative.toAdd y = a; revert a; decide

private def c6ZMod3Cocycle : NormCocycle (Multiplicative (ZMod 6)) (ZMod 3) where
  toFun p :=
    if p.1 = 1 ∨ p.2 = 1 then 0
    else if (Multiplicative.toAdd p.1).val < (Multiplicative.toAdd p.2).val then 1 else 0
  map_one_left' _ := by simp only [true_or, ↓reduceIte]
  map_one_right' _ := by simp only [or_true, ↓reduceIte]

private theorem c6ZMod3Cocycle_comm_iff (x : Multiplicative (ZMod 6)) :
    (∀ y, c6ZMod3Cocycle (x, y) = c6ZMod3Cocycle (y, x)) ↔ x = 1 := by
  constructor
  · intro h
    have hx : ∀ a : ZMod 6,
        (∀ y : Multiplicative (ZMod 6),
          c6ZMod3Cocycle (Multiplicative.ofAdd a, y) =
            c6ZMod3Cocycle (y, Multiplicative.ofAdd a)) →
        Multiplicative.ofAdd a = (1 : Multiplicative (ZMod 6)) := by
      intro a ha
      fin_cases a
      · rfl
      · exact absurd (ha (Multiplicative.ofAdd 2)) (by decide)
      · exact absurd (ha (Multiplicative.ofAdd 1)) (by decide)
      · exact absurd (ha (Multiplicative.ofAdd 1)) (by decide)
      · exact absurd (ha (Multiplicative.ofAdd 1)) (by decide)
      · exact absurd (ha (Multiplicative.ofAdd 1)) (by decide)
    have h' : ∀ y, c6ZMod3Cocycle (Multiplicative.ofAdd (Multiplicative.toAdd x), y) =
        c6ZMod3Cocycle (y, Multiplicative.ofAdd (Multiplicative.toAdd x)) := by
      simpa using h
    simpa using hx (Multiplicative.toAdd x) h'
  · rintro rfl y
    rw [c6ZMod3Cocycle.map_one_left, c6ZMod3Cocycle.map_one_right]

private theorem card_qExactStretched_zmod6_3_lt :
    Nat.card (QExactStretched (Multiplicative (ZMod 6)) 3 1 2) <
      Nat.card (QExact (Multiplicative (ZMod 6)) 3 1) := by
  classical
  let L := CartesianLoop c6ZMod3Cocycle
  have h18 : Nat.card L = Nat.card (Multiplicative (ZMod 6)) * 3 ^ 1 := by
    rw [CartesianLoop.natCard, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      Nat.card_zmod]
    norm_num
  have hcenter : ∀ p : L, p ∈ Loop.center L ↔ p.fst = 1 := fun p ↦ by
    refine ⟨fun hp ↦ ?_, fun hf ↦ by
      rw [← CartesianLoop.eta p, hf]; exact CartesianLoop.inl_mem_center _ p.snd⟩
    rw [← CartesianLoop.eta p, CartesianLoop.mem_center_iff] at hp
    exact (c6ZMod3Cocycle_comm_iff p.fst).mp hp.2.1
  have hZ3_eq : Loop.centerTorsionSet L 3 = CartesianLoop.centerSubloop c6ZMod3Cocycle := by
    ext p; constructor
    · intro hp; exact (hcenter p).mp hp.1
    · intro hp
      refine ⟨(hcenter p).mpr hp, ?_⟩
      have heq : p = CartesianLoop.inl c6ZMod3Cocycle (Multiplicative.ofAdd p.snd) :=
        CartesianLoop.ext hp rfl
      have hm := Loop.map_powLeft (CartesianLoop.inl c6ZMod3Cocycle) (Multiplicative.ofAdd p.snd) 3
      rw [heq, ← hm, powLeft_eq_pow_of_group, ← ofAdd_nsmul,
        show (3 : ℕ) • p.snd = 0 from by generalize p.snd = a; revert a; decide,
        ofAdd_zero, map_one]
  have hZ2_eq : Loop.centerTorsionSet L 2 = {1} := by
    refine Set.eq_singleton_iff_unique_mem.mpr
      ⟨(Loop.isSubloop_centerTorsionSet L 2).one_mem, fun p hp ↦ ?_⟩
    have hf : p.fst = 1 := (hcenter p).mp hp.1
    have heq : p = CartesianLoop.inl c6ZMod3Cocycle (Multiplicative.ofAdd p.snd) :=
      CartesianLoop.ext hf rfl
    have hpow : Loop.powLeft L p 2 = 1 := hp.2
    have hm := Loop.map_powLeft (CartesianLoop.inl c6ZMod3Cocycle) (Multiplicative.ofAdd p.snd) 2
    rw [heq, ← hm, powLeft_eq_pow_of_group, ← ofAdd_nsmul] at hpow
    have h0 : (2 : ℕ) • p.snd = 0 := by
      have hinj := (CartesianLoop.isNuclearExtension c6ZMod3Cocycle).1.1
      exact Multiplicative.ofAdd.injective ((hinj (hpow.trans (map_one _).symm)).trans
        ofAdd_zero.symm)
    have hsnd : p.snd = 0 := (by decide : ∀ a : ZMod 3, (2 : ℕ) • a = 0 → a = 0) p.snd h0
    exact CartesianLoop.ext hf hsnd
  have hex3 : IsPExact L 3 1 := by
    rw [isPExact_def, ← Loop.natCard_centerTorsionSet_eq, hZ3_eq]
    let _ := Loop.subloopLoop L (CartesianLoop.isSubloop_centerSubloop c6ZMod3Cocycle)
    rw [← Nat.card_congr (CartesianLoop.centerSubloopEquiv c6ZMod3Cocycle).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    norm_num
  have hQ : Nonempty (Loop.Quotient (Loop.centerTorsionSet L 3)
      (Loop.isNormalSubloop_centerTorsionSet L 3) ≃* Multiplicative (ZMod 6)) := by
    have hcon := Loop.Quotient.congr (Loop.isNormalSubloop_centerTorsionSet L 3)
      (CartesianLoop.isNormalSubloop_centerSubloop c6ZMod3Cocycle) (MulEquiv.refl L)
      (by simpa using hZ3_eq)
    exact ⟨hcon.trans (CartesianLoop.quotientEquiv c6ZMod3Cocycle)⟩
  let c₀ := LoopIsoClass.of L h18
  have hc₀_ex : c₀ ∈ QExact (Multiplicative (ZMod 6)) 3 1 :=
    (mem_QExact_of_iff 3 1 L h18).mpr ⟨hex3, hQ⟩
  have hc₀_not : c₀ ∉ QExactStretched (Multiplicative (ZMod 6)) 3 1 2 := by
    intro hst
    change c₀ ∈ QExact (Multiplicative (ZMod 6)) 3 1 ∧
      Loop.centerTorsionSet (BundledLoop.ofLoop h18).Carrier 2 ≠ {1} at hst
    apply hst.2
    have himg : BundledLoop.ofLoopEquiv h18 '' Loop.centerTorsionSet L 2 =
        Loop.centerTorsionSet (BundledLoop.ofLoop h18).Carrier 2 := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        exact (Loop.map_mem_centerTorsionSet_iff (BundledLoop.ofLoopEquiv h18) 2 x).mpr hx
      · intro hy
        exact ⟨(BundledLoop.ofLoopEquiv h18).symm y,
          (Loop.map_mem_centerTorsionSet_iff (BundledLoop.ofLoopEquiv h18) 2 _).mp
            (by simpa using hy), (BundledLoop.ofLoopEquiv h18).apply_symm_apply y⟩
    rw [← himg, hZ2_eq]; ext y; simp [map_one]
  rw [natCard_set_eq_toFinset_card, natCard_set_eq_toFinset_card]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun c hc ↦
    (Set.Finite.mem_toFinset _).mpr ((Set.Finite.mem_toFinset _).mp hc).1, fun heq ↦
      hc₀_not ((Set.Finite.mem_toFinset _).mp
        (heq ▸ (Set.Finite.mem_toFinset _).mpr hc₀_ex))⟩)

private theorem sum_filter_isPTame_lt_ts {m p d : ℕ} [Fact p.Prime]
    (hcard_m : Nat.card (Multiplicative (ZMod m)) = m) [NeZero m]
    {r : ℕ} [Fact r.Prime] (hpr : p ≠ r)
    (hcardZp : Nat.card (Loop.centerTorsion (Multiplicative (ZMod m)) p) = p)
    {z w : Multiplicative (ZMod m)}
    (hz : z ∈ Loop.centerTorsionSet (Multiplicative (ZMod m)) p) (hz1 : z ≠ 1)
    (hw : w ∈ Loop.centerTorsionSet (Multiplicative (ZMod m)) r) (hw1 : w ≠ 1)
    (hpos : 0 < Nat.card (QExact (Multiplicative (ZMod m)) p d)) :
    let _ : DecidablePred (fun F : LoopIsoClass m ↦ IsPTame F.rep p) := Classical.decPred _
    (∑ F ∈ (nplFinset m).filter (fun F ↦ IsPTame F.rep p), Nat.card (QExact F.rep p d)) <
      TS m p d := by
  classical
  let c := LoopIsoClass.of (Multiplicative (ZMod m)) hcard_m
  obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff c hcard_m).mpr rfl
  have hnil : Loop.IsCentrallyNilpotent (Multiplicative (ZMod m)) :=
    Loop.isCentrallyNilpotent_group_iff.mpr inferInstance
  have hc_mem : c ∈ nplFinset m := by
    rw [mem_nplFinset_iff, mem_NPL_of_iff]; exact hnil
  have hc_tame12 : IsPTameNonexact c.rep p := by
    apply p_tame_nonexact_of_card_centerTorsion_eq p
    rw [Nat.card_congr (Loop.centerTorsionEquiv e p).toEquiv]; exact hcardZp
  have hc_ptame : c ∈ nplPTameFinset m p := (mem_nplPTameFinset_iff).mpr ⟨hc_mem, hc_tame12⟩
  have hc_not : c ∉ (nplFinset m).filter (fun F ↦ IsPTame F.rep p) := by
    rw [Finset.mem_filter]; rintro ⟨_, ht⟩
    exact not_isPTame_of_mulEquiv_zmod hpr e hcardZp hz hz1 hw hw1 ht
  have hpos_c : 0 < Nat.card (QExact c.rep p d) := by
    rw [Nat.card_congr (QExact.equivOfMulEquiv e p d)]; exact hpos
  rw [ts_def]
  exact Finset.sum_lt_sum_of_subset
    (fun F hF ↦ by
      rw [Finset.mem_filter] at hF
      exact (mem_nplPTameFinset_iff).mpr ⟨hF.1, hF.2.1⟩)
    hc_ptame hc_not hpos_c (fun _ _ _ ↦ Nat.zero_le _)

/-- Counterexample showing that `C_6` (`p = 2, 3`) and `C_{10}` (`p = 2`) satisfy `IsPTameNonexact`
(`(12)`) yet fail `IsPTame` (`(12) ∧ (13)`), so filtering `TS` / `TSStretched` (`eq:NL-m-pd`,
`eq:NL-m-pd-r` at `main.tex:955–961`) by literal `IsPTame` strictly undercounts orders `12`,
`18`, `20`, and `24` (`nplPTameFinset` must use `IsPTameNonexact`). -/
theorem errata_ts_isPTame_literal_counterexample :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : ∀ (m p : ℕ) [Fact p.Prime],
        DecidablePred (fun F : LoopIsoClass m ↦ IsPTame F.rep p) :=
      fun _ _ _ ↦ Classical.decPred _
    (IsPTameNonexact (Multiplicative (ZMod 6)) 2 ∧
      ¬ IsPTame (Multiplicative (ZMod 6)) 2) ∧
    (IsPTameNonexact (Multiplicative (ZMod 6)) 3 ∧
      ¬ IsPTame (Multiplicative (ZMod 6)) 3) ∧
    (IsPTameNonexact (Multiplicative (ZMod 10)) 2 ∧
      ¬ IsPTame (Multiplicative (ZMod 10)) 2) ∧
    ((∑ F ∈ (nplFinset 6).filter (fun F ↦ IsPTame F.rep 2),
        Nat.card (QExact F.rep 2 1)) < TS 6 2 1) ∧
    ((∑ F ∈ (nplFinset 6).filter (fun F ↦ IsPTame F.rep 3),
        (Nat.card (QExact F.rep 3 1) - Nat.card (QExactStretched F.rep 3 1 2))) <
      TSStretched 6 3 1 2) ∧
    ((∑ F ∈ (nplFinset 10).filter (fun F ↦ IsPTame F.rep 2),
        Nat.card (QExact F.rep 2 1)) < TS 10 2 1) ∧
    ((∑ F ∈ (nplFinset 6).filter (fun F ↦ IsPTame F.rep 2),
        Nat.card (QExact F.rep 2 2)) < TS 6 2 2) := by
  intro _ _ _ _
  have hZ6_2 : Nat.card (Loop.centerTorsion (Multiplicative (ZMod 6)) 2) = 2 := by
    rw [natCard_centerTorsion_zmod]; decide
  have hZ6_3 : Nat.card (Loop.centerTorsion (Multiplicative (ZMod 6)) 3) = 3 := by
    rw [natCard_centerTorsion_zmod]; decide
  have hZ10_2 : Nat.card (Loop.centerTorsion (Multiplicative (ZMod 10)) 2) = 2 := by
    rw [natCard_centerTorsion_zmod]; decide
  have hz6_2 : Multiplicative.ofAdd (3 : ZMod 6) ∈
      Loop.centerTorsionSet (Multiplicative (ZMod 6)) 2 :=
    (zmod_mem_centerTorsionSet_iff _).mpr (by decide)
  have hz6_3 : Multiplicative.ofAdd (2 : ZMod 6) ∈
      Loop.centerTorsionSet (Multiplicative (ZMod 6)) 3 :=
    (zmod_mem_centerTorsionSet_iff _).mpr (by decide)
  have hz10_2 : Multiplicative.ofAdd (5 : ZMod 10) ∈
      Loop.centerTorsionSet (Multiplicative (ZMod 10)) 2 :=
    (zmod_mem_centerTorsionSet_iff _).mpr (by decide)
  have hz10_5 : Multiplicative.ofAdd (2 : ZMod 10) ∈
      Loop.centerTorsionSet (Multiplicative (ZMod 10)) 5 :=
    (zmod_mem_centerTorsionSet_iff _).mpr (by decide)
  have hc6_2 : ¬ IsPTame (Multiplicative (ZMod 6)) 2 :=
    not_isPTame_of_mulEquiv_zmod (by decide) (MulEquiv.refl _) hZ6_2 hz6_2 (by decide)
      hz6_3 (by decide)
  have hc6_3 : ¬ IsPTame (Multiplicative (ZMod 6)) 3 :=
    not_isPTame_of_mulEquiv_zmod (by decide) (MulEquiv.refl _) hZ6_3 hz6_3 (by decide)
      hz6_2 (by decide)
  have hc10_2 : ¬ IsPTame (Multiplicative (ZMod 10)) 2 :=
    not_isPTame_of_mulEquiv_zmod (by decide) (MulEquiv.refl _) hZ10_2 hz10_2 (by decide)
      hz10_5 (by decide)
  have hcard6 : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcard10 : Nat.card (Multiplicative (ZMod 10)) = 10 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  refine ⟨⟨p_tame_nonexact_of_card_centerTorsion_eq 2 hZ6_2, hc6_2⟩,
    ⟨p_tame_nonexact_of_card_centerTorsion_eq 3 hZ6_3, hc6_3⟩,
    ⟨p_tame_nonexact_of_card_centerTorsion_eq 2 hZ10_2, hc10_2⟩,
    sum_filter_isPTame_lt_ts hcard6 (by decide) hZ6_2 hz6_2 (by decide) hz6_3 (by decide)
      card_qExact_zmod12_pos,
    ?_,
    sum_filter_isPTame_lt_ts hcard10 (by decide) hZ10_2 hz10_2 (by decide) hz10_5 (by decide)
      card_qExact_zmod20_pos,
    sum_filter_isPTame_lt_ts hcard6 (by decide) hZ6_2 hz6_2 (by decide) hz6_3 (by decide)
      card_qExact_zmod24_pos⟩
  let c := LoopIsoClass.of (Multiplicative (ZMod 6)) hcard6
  obtain ⟨e⟩ := (LoopIsoClass.nonempty_mulEquiv_rep_iff c hcard6).mpr rfl
  have hc_mem : c ∈ nplFinset 6 := by
    rw [mem_nplFinset_iff, mem_NPL_of_iff]
    exact Loop.isCentrallyNilpotent_group_iff.mpr inferInstance
  have hc_tame12 : IsPTameNonexact c.rep 3 := by
    apply p_tame_nonexact_of_card_centerTorsion_eq 3
    rw [Nat.card_congr (Loop.centerTorsionEquiv e 3).toEquiv]; exact hZ6_3
  have hc_ptame : c ∈ nplPTameFinset 6 3 := (mem_nplPTameFinset_iff).mpr ⟨hc_mem, hc_tame12⟩
  have hc_not : c ∉ (nplFinset 6).filter (fun F ↦ IsPTame F.rep 3) := by
    rw [Finset.mem_filter]; rintro ⟨_, ht⟩
    exact not_isPTame_of_mulEquiv_zmod (by decide) e hZ6_3 hz6_3 (by decide) hz6_2
      (by decide) ht
  have hst_lt : Nat.card (QExactStretched c.rep 3 1 2) < Nat.card (QExact c.rep 3 1) := by
    have hQ : Nat.card (QExact c.rep 3 1) = Nat.card (QExact (Multiplicative (ZMod 6)) 3 1) :=
      Nat.card_congr (QExact.equivOfMulEquiv e 3 1)
    have hSt : Nat.card (QExactStretched c.rep 3 1 2) =
        Nat.card (QExactStretched (Multiplicative (ZMod 6)) 3 1 2) := by
      refine Nat.card_congr
        { toFun := fun x ↦
            let y := QExact.equivOfMulEquiv e 3 1 ⟨x.1, x.2.1⟩
            ⟨y.1, by
              have hx := x.2
              rw [← LoopIsoClass.of_rep x.1, mem_qExactStretched_of_iff] at hx
              change LoopIsoClass.of x.1.rep _ ∈ QExactStretched (Multiplicative (ZMod 6)) 3 1 2
              rw [mem_qExactStretched_of_iff]
              exact ⟨y.2, hx.2⟩⟩
          invFun := fun x ↦
            let y := (QExact.equivOfMulEquiv e 3 1).symm ⟨x.1, x.2.1⟩
            ⟨y.1, by
              have hx := x.2
              rw [← LoopIsoClass.of_rep x.1, mem_qExactStretched_of_iff] at hx
              change LoopIsoClass.of x.1.rep _ ∈ QExactStretched c.rep 3 1 2
              rw [mem_qExactStretched_of_iff]
              exact ⟨y.2, hx.2⟩⟩
          left_inv := fun x ↦ Subtype.ext <|
            congrArg (Subtype.val : QExact c.rep 3 1 → _)
              ((QExact.equivOfMulEquiv e 3 1).left_inv ⟨x.1, x.2.1⟩)
          right_inv := fun x ↦ Subtype.ext <|
            congrArg (Subtype.val : QExact (Multiplicative (ZMod 6)) 3 1 → _)
              ((QExact.equivOfMulEquiv e 3 1).right_inv ⟨x.1, x.2.1⟩) }
    rw [hQ, hSt]; exact card_qExactStretched_zmod6_3_lt
  rw [tsStretched_def]
  exact Finset.sum_lt_sum_of_subset
    (fun F hF ↦ by
      rw [Finset.mem_filter] at hF
      exact (mem_nplPTameFinset_iff).mpr ⟨hF.1, hF.2.1⟩)
    hc_ptame hc_not (Nat.sub_pos_of_lt hst_lt) (fun _ _ _ ↦ Nat.zero_le _)

end TSLiteralPTame

end Papers.arxiv_2602_17788
