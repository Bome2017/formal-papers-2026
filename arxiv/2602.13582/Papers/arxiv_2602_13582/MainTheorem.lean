module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard and Luca Sabatini,
"Expanding groups with large diameter", arXiv:2602.13582 (v1),
https://arxiv.org/abs/2602.13582. Original paper copyright (c) 2026 Sean Eberhard and
Luca Sabatini, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2602_13582.DiameterUpperBound
public import Papers.arxiv_2602_13582.ExponentialSumsSwitching
public import Papers.arxiv_2602_13582.KazhdanReduction

import PaperLib.GroupTheory.KazhdanConstant.Kassabov
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Expanding Finite Groups with Super-Polylogarithmic Cayley Diameter (`arXiv:2602.13582v1`)

Combines the permutational exponential-sum bound (`ExponentialSumsSwitching`), the semidirect
Kazhdan reduction (`KazhdanReduction`), Kassabov's theorem for symmetric groups
(`PaperLib.GroupTheory.KazhdanConstant.Kassabov`), and the Lee-metric diameter bounds
(`DiameterLowerBound` and `DiameterUpperBound`) to prove the main theorem of Sean Eberhard and
Luca Sabatini, *Expanding groups with large diameter* (`arXiv:2602.13582v1`), and derive negative
resolutions of Pyber & Szabó Question 23 and Bajpai–Dona Question 5.

## Main declarations

- **Uniform bounded-degree expander construction**:
  `exists_expanding_semidirectGenFinset` and `eberhardSabatiniGroup_two_five_witness`.
- **Main theorem**:
  `eberhardSabatini_explicit_family` (constructive form) and
  `eberhardSabatini_expanding_groups_large_diameter` (existential form).
- **Logarithmic expander diameter and negative question resolutions**:
  `diam_le_log_of_isExpander` (Section 2 remark), `not_pyber_szabo_question_23`, and
  `not_bajpai_dona_question_5` (Bajpai–Dona Question 5).
-/

namespace Papers.arxiv_2602_13582

open scoped BigOperators Papers.arxiv_2602_13582

universe u v

public section

/-! ### Uniform Bounded-Degree Expander Construction and Small-Parameter Witness -/

/-- Uniform bounded-degree expander construction for `EberhardSabatiniGroup n p`: there exist
universal constants `δ, ε > 0` and `L : ℕ` such that for every `n ≥ 2` and every prime
`p ≤ exp(δ * n)`, `EberhardSabatiniGroup n p` admits a generating finset `X` of cardinality at most
`L` whose Cayley Serre multigraph is an `ε`-expander. -/
theorem exists_expanding_semidirectGenFinset :
    ∃ (δ ε : ℝ) (L : ℕ), 0 < δ ∧ 0 < ε ∧
      ∀ (n p : ℕ) [Fact p.Prime], 2 ≤ n → (p : ℝ) ≤ Real.exp (δ * (n : ℝ)) →
        ∃ X : Finset (EberhardSabatiniGroup n p),
          X.card ≤ L ∧
          Subgroup.closure (X : Set (EberhardSabatiniGroup n p)) = ⊤ ∧
          (cayleyMultigraph (EberhardSabatiniGroup n p)
            (X : Set (EberhardSabatiniGroup n p))).IsExpander ε := by
  obtain ⟨δ_es, ε_es, hδ_es, hε_es, hexpSum⟩ := exists_deletedPerm_expSum_bound
  obtain ⟨L_k, ε_k, hε_k, hkass⟩ := Equiv.Perm.kassabov_exists_expanding_generators
  let L : ℕ := L_k + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos L_k)
  let κ : ℝ := (1 / 24 : ℝ) * Real.sqrt ε_es * ε_k
  have hκ_pos : 0 < κ := by
    have hsqrt : 0 < Real.sqrt ε_es := Real.sqrt_pos.mpr hε_es
    positivity
  let ε : ℝ := κ ^ 2 / (2 * (L : ℝ))
  refine ⟨δ_es, ε, L, hδ_es, by positivity, fun n p _ hn hp_le ↦ ?_⟩
  obtain ⟨v_raw, hv_mem, hv_bd⟩ := hexpSum n p (by omega : 1 ≤ n) Fact.out hp_le
  let v : deletedPermSubmodule n p := ⟨v_raw, hv_mem⟩
  obtain ⟨T, hT_card, _, hT_kaz⟩ := hkass n hn
  let X : Finset (EberhardSabatiniGroup n p) := semidirectGenFinset v T
  have hX_card : X.card ≤ L :=
    (card_semidirectGenFinset_le v T).trans (Nat.add_le_add_right hT_card 1)
  have hX_kaz :
      κ ≤ kazhdanConstant (EberhardSabatiniGroup n p)
        (X : Set (EberhardSabatiniGroup n p)) := by
    rw [coe_semidirectGenFinset]
    exact kazhdanConstant_eberhardSabatiniGroup_ge hn hv_bd hT_kaz
  have hX_gen : Subgroup.closure (X : Set (EberhardSabatiniGroup n p)) = ⊤ :=
    Subgroup.closure_eq_top_of_kazhdanConstant_pos (hκ_pos.trans_le hX_kaz)
  refine ⟨X, hX_card, hX_gen, ?_⟩
  have : Nontrivial (EberhardSabatiniGroup n p) := nontrivial_eberhardSabatiniGroup hn
  have hX_ne : (X : Set (EberhardSabatiniGroup n p)).Nonempty :=
    Finset.coe_nonempty.mpr (semidirectGenFinset_nonempty v T)
  have hX_card_pos : (0 : ℝ) < (X.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (semidirectGenFinset_nonempty v T))
  have hX_card_le : (X.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hX_card
  rw [TauCeti.SerreGraph.isExpander_iff, ← Group.cayleySpectralGap_def]
  have hdhrv := Group.kazhdanConstant_sq_div_le_cayleySpectralGap hX_ne
  rw [Set.ncard_coe_finset] at hdhrv
  have hsq :
      κ ^ 2 ≤ kazhdanConstant (EberhardSabatiniGroup n p)
        (X : Set (EberhardSabatiniGroup n p)) ^ 2 :=
    pow_le_pow_left₀ hκ_pos.le hX_kaz 2
  calc
    ε = κ ^ 2 / (2 * (L : ℝ)) := rfl
    _ ≤ κ ^ 2 / (2 * (X.card : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg κ) (by positivity) (by linarith)
    _ ≤ kazhdanConstant (EberhardSabatiniGroup n p)
          (X : Set (EberhardSabatiniGroup n p)) ^ 2 / (2 * (X.card : ℝ)) :=
          div_le_div_of_nonneg_right hsq (by positivity)
    _ ≤ Group.cayleySpectralGap (EberhardSabatiniGroup n p)
          (X : Set (EberhardSabatiniGroup n p)) := hdhrv

/-- Concrete non-degenerate witness under standard Lean axioms at `(n, p) = (2, 5)`:
`EberhardSabatiniGroup 2 5` is nontrivial of order `10`, `largeDiamGenFinset 2 5` generates the
group with positive Cayley spectral gap, and its Cayley multigraph diameter lies in `[2, 3]`
(strictly below `(5 * 2) / 2 = 5`). -/
theorem eberhardSabatiniGroup_two_five_witness :
    Nontrivial (EberhardSabatiniGroup 2 5) ∧
      Fintype.card (EberhardSabatiniGroup 2 5) = 10 ∧
      Subgroup.closure
        (largeDiamGenFinset 2 5 : Set (EberhardSabatiniGroup 2 5)) = ⊤ ∧
      0 < cayleySpectralGap (EberhardSabatiniGroup 2 5)
        (largeDiamGenFinset 2 5 : Set (EberhardSabatiniGroup 2 5)) ∧
      2 ≤ (cayleyMultigraph (EberhardSabatiniGroup 2 5)
        (largeDiamGenFinset 2 5 : Set (EberhardSabatiniGroup 2 5))).diam ∧
      (cayleyMultigraph (EberhardSabatiniGroup 2 5)
        (largeDiamGenFinset 2 5 : Set (EberhardSabatiniGroup 2 5))).diam ≤ 3 := by
  have hnt : Nontrivial (EberhardSabatiniGroup 2 5) :=
    nontrivial_eberhardSabatiniGroup (p := 5) (le_refl 2)
  have hcard : Fintype.card (EberhardSabatiniGroup 2 5) = 10 := by
    rw [card_eberhardSabatiniGroup (p := 5) (by omega : 1 ≤ 2)]
    norm_num [Nat.factorial]
  have hgen :
      Subgroup.closure
        (largeDiamGenFinset 2 5 : Set (EberhardSabatiniGroup 2 5)) = ⊤ :=
    closure_largeDiamGenFinset_eq_top (p := 5) (le_refl 2)
  have hgap_pos :
      0 < cayleySpectralGap (EberhardSabatiniGroup 2 5)
        (largeDiamGenFinset 2 5 : Set (EberhardSabatiniGroup 2 5)) := by
    have hdef :
        cayleySpectralGap (EberhardSabatiniGroup 2 5)
          (largeDiamGenFinset 2 5 : Set (EberhardSabatiniGroup 2 5)) =
          (cayleyMultigraph (EberhardSabatiniGroup 2 5)
            (largeDiamGenFinset 2 5 : Set (EberhardSabatiniGroup 2 5))).spectralGap :=
      Group.cayleySpectralGap_def _ _
    rw [hdef,
      TauCeti.SerreGraph.spectralGap_pos_iff_connected
        (Group.isRegularOfDegree_cayleyMultigraph_coe _ _),
      Group.connected_cayleyMultigraph_iff]
    exact hgen
  have hlb :
      2 ≤ (cayleyMultigraph (EberhardSabatiniGroup 2 5)
        (largeDiamGenFinset 2 5 : Set (EberhardSabatiniGroup 2 5))).diam :=
    half_prime_le_diam_largeDiamGenFinset (p := 5) (le_refl 2)
  have hub :
      (cayleyMultigraph (EberhardSabatiniGroup 2 5)
        (largeDiamGenFinset 2 5 : Set (EberhardSabatiniGroup 2 5))).diam ≤ 3 :=
    Group.diam_cayleyMultigraph_le_iff_mulCayley.mpr
      (dist_mulCayley_largeDiamGenFinset_two_le (p := 5))
  exact ⟨hnt, hcard, hgen, hgap_pos, hlb, hub⟩

/-! ### Main Theorem: Expanding Groups with Super-Polylogarithmic Diameter -/

private lemma nat_factorial_le_pow : ∀ m : ℕ, m.factorial ≤ m ^ m
  | 0 => le_rfl
  | m + 1 => by
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (m + 1)
      ((nat_factorial_le_pow m).trans (Nat.pow_le_pow_left (Nat.le_succ m) m))

private lemma nat_self_le_factorial : ∀ m : ℕ, 1 ≤ m → m ≤ m.factorial
  | 0, hm => absurd hm (by omega)
  | m + 1, _ => by
    rw [Nat.factorial_succ]
    exact Nat.le_mul_of_pos_right (m + 1) (Nat.factorial_pos m)

/-- Constructive form of the main theorem of Eberhard and Sabatini: there exist
constants `δ, ε > 0`, a degree bound `L : ℕ`, a strictly increasing dimension sequence `m : ℕ → ℕ`
with `2 ≤ m n`, and primes `p : ℕ → ℕ` such that the groups
`G_n = EberhardSabatiniGroup (m n) (p n) = V₀(m n, p n) ⋊ S_{m n}` satisfy `|G_n| → ∞` and admit
generating finsets `X_n, Y_n` with `|X_n| ≤ L`, `|Y_n| ≤ 3`, `Cay(G_n, X_n)` an `ε`-expander, and
`exp(δ √(log |G_n|)) ≤ diam(Cay(G_n, Y_n))` for every `n : ℕ`. -/
theorem eberhardSabatini_explicit_family :
    ∃ (δ ε : ℝ) (L : ℕ) (m p : ℕ → ℕ) (_ : ∀ n, 2 ≤ m n) (_ : ∀ n, Fact (p n).Prime)
      (X : ∀ n, Finset (EberhardSabatiniGroup (m n) (p n))),
      0 < δ ∧ 0 < ε ∧ StrictMono m ∧
      Filter.Tendsto
        (fun n ↦ Nat.card (EberhardSabatiniGroup (m n) (p n))) Filter.atTop Filter.atTop ∧
      (∀ n, (X n).card ≤ L ∧
        (largeDiamGenFinset (m n) (p n)).card ≤ 3) ∧
      (∀ n,
        Subgroup.closure
          (X n : Set (EberhardSabatiniGroup (m n) (p n))) = ⊤ ∧
        Subgroup.closure
          (largeDiamGenFinset (m n) (p n) :
            Set (EberhardSabatiniGroup (m n) (p n))) = ⊤) ∧
      (∀ n,
        (cayleyMultigraph (EberhardSabatiniGroup (m n) (p n))
          (X n : Set (EberhardSabatiniGroup (m n) (p n)))).IsExpander ε) ∧
      (∀ n,
        Real.exp
          (δ * Real.sqrt (Real.log (Nat.card (EberhardSabatiniGroup (m n) (p n)) : ℝ))) ≤
          ((cayleyMultigraph (EberhardSabatiniGroup (m n) (p n))
            (largeDiamGenFinset (m n) (p n) :
              Set (EberhardSabatiniGroup (m n) (p n)))).diam : ℝ)) := by
  obtain ⟨δ_es, ε_exp, L₀, hδ_es, hε_exp, hexp_gen⟩ := exists_expanding_semidirectGenFinset
  let r : ℝ := min (δ_es / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_es) (by norm_num)
  have hr_le_δ : 2 * r ≤ δ_es := by
    have h1 : r ≤ δ_es / 2 := min_le_left _ _
    linarith
  have hr_le_one : 2 * r ≤ 1 := by
    have h1 : r ≤ 1 / 2 := min_le_right _ _
    linarith
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (4 / r)
  let N₀ : ℕ := max 2 k₀
  let m : ℕ → ℕ := fun n ↦ n + N₀
  have hm : ∀ n : ℕ, 2 ≤ m n := fun n ↦ (le_max_left 2 k₀).trans (Nat.le_add_left N₀ n)
  have hm_strict : StrictMono m := fun a b hab ↦ Nat.add_lt_add_right hab N₀
  have hrm_ge4 : ∀ n : ℕ, 4 ≤ r * (m n : ℝ) := fun n ↦ by
    have hk₀_le : (k₀ : ℝ) ≤ (m n : ℝ) := by
      exact_mod_cast (le_max_right 2 k₀).trans (Nat.le_add_left N₀ n)
    have hgt : 4 / r < (m n : ℝ) := hk₀.trans_le hk₀_le
    linarith [((div_lt_iff₀ hr_pos).mp hgt).le]
  have hexp_half_ge3 : ∀ n : ℕ, 3 ≤ Real.exp (r * (m n : ℝ) / 2) := fun n ↦ by
    have h1 := Real.add_one_le_exp (r * (m n : ℝ) / 2)
    linarith [hrm_ge4 n]
  have hexp_ge9 : ∀ n : ℕ, 9 ≤ Real.exp (r * (m n : ℝ)) := fun n ↦ by
    have h3 := hexp_half_ge3 n
    have hsq : Real.exp (r * (m n : ℝ) / 2) * Real.exp (r * (m n : ℝ) / 2) =
        Real.exp (r * (m n : ℝ)) := by rw [← Real.exp_add]; ring_nf
    nlinarith
  let M : ℕ → ℕ := fun n ↦ Nat.floor (Real.exp (r * (m n : ℝ)))
  have hM_ne : ∀ n : ℕ, M n ≠ 0 := fun n ↦ by
    have h9 : 9 ≤ M n := Nat.le_floor (by exact_mod_cast hexp_ge9 n)
    omega
  have hex_p : ∀ n : ℕ, ∃ q : ℕ, q.Prime ∧ M n < q ∧ q ≤ 2 * M n :=
    fun n ↦ Nat.exists_prime_lt_and_le_two_mul (M n) (hM_ne n)
  let p : ℕ → ℕ := fun n ↦ Classical.choose (hex_p n)
  have hp_spec : ∀ n : ℕ, (p n).Prime ∧ M n < p n ∧ p n ≤ 2 * M n :=
    fun n ↦ Classical.choose_spec (hex_p n)
  have hp_prime : ∀ n : ℕ, (p n).Prime := fun n ↦ (hp_spec n).1
  have hp_gt_exp : ∀ n : ℕ, Real.exp (r * (m n : ℝ)) < (p n : ℝ) := fun n ↦ by
    have hlt_add : Real.exp (r * (m n : ℝ)) < (M n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM_succ : M n + 1 ≤ p n := (hp_spec n).2.1
    have hcast : (M n : ℝ) + 1 ≤ (p n : ℝ) := by exact_mod_cast hM_succ
    exact hlt_add.trans_le hcast
  have hp_le_exp2r : ∀ n : ℕ, (p n : ℝ) ≤ Real.exp (2 * r * (m n : ℝ)) := fun n ↦ by
    have hp_2M : (p n : ℝ) ≤ 2 * (M n : ℝ) := by exact_mod_cast (hp_spec n).2.2
    have hM_le : (M n : ℝ) ≤ Real.exp (r * (m n : ℝ)) :=
      Nat.floor_le (Real.exp_pos _).le
    have h9 := hexp_ge9 n
    have hsq : Real.exp (r * (m n : ℝ)) * Real.exp (r * (m n : ℝ)) =
        Real.exp (2 * r * (m n : ℝ)) := by rw [← Real.exp_add]; ring_nf
    nlinarith [Real.exp_pos (r * (m n : ℝ))]
  have hp_le_δ : ∀ n : ℕ, (p n : ℝ) ≤ Real.exp (δ_es * (m n : ℝ)) := fun n ↦
    (hp_le_exp2r n).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr_le_δ (Nat.cast_nonneg (m n))))
  have hp_fact : ∀ n : ℕ, Fact (p n).Prime := fun n ↦ ⟨hp_prime n⟩
  have hex_X : ∀ n : ℕ,
      ∃ X : Finset (EberhardSabatiniGroup (m n) (p n)),
        X.card ≤ L₀ ∧
        Subgroup.closure (X : Set (EberhardSabatiniGroup (m n) (p n))) = ⊤ ∧
        (cayleyMultigraph (EberhardSabatiniGroup (m n) (p n))
          (X : Set (EberhardSabatiniGroup (m n) (p n)))).IsExpander ε_exp :=
    fun n ↦ @hexp_gen (m n) (p n) (hp_fact n) (hm n) (hp_le_δ n)
  let X : ∀ n, Finset (EberhardSabatiniGroup (m n) (p n)) := fun n ↦ Classical.choose (hex_X n)
  have hX_spec : ∀ n : ℕ,
      (X n).card ≤ L₀ ∧
      Subgroup.closure (X n : Set (EberhardSabatiniGroup (m n) (p n))) = ⊤ ∧
      (cayleyMultigraph (EberhardSabatiniGroup (m n) (p n))
        (X n : Set (EberhardSabatiniGroup (m n) (p n)))).IsExpander ε_exp :=
    fun n ↦ Classical.choose_spec (hex_X n)
  let δ : ℝ := r / (2 * Real.sqrt 2)
  have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
  refine ⟨δ, ε_exp, L₀, m, p, hm, hp_fact, X, hδ_pos, hε_exp, hm_strict, ?_, ?_, ?_, ?_, ?_⟩
  · refine Filter.tendsto_atTop_mono (fun n ↦ ?_) Filter.tendsto_id
    rw [Nat.card_eq_fintype_card, card_eberhardSabatiniGroup (by have := hm n; omega : 1 ≤ m n)]
    have hp_pow : 1 ≤ (p n) ^ (m n - 1) := Nat.one_le_pow _ _ (hp_prime n).pos
    have hm_fac : m n ≤ (m n).factorial := nat_self_le_factorial (m n) (by have := hm n; omega)
    have hn_le_m : n ≤ m n := Nat.le_add_right n N₀
    calc
      n ≤ m n := hn_le_m
      _ ≤ (m n).factorial := hm_fac
      _ = 1 * (m n).factorial := (Nat.one_mul _).symm
      _ ≤ (p n) ^ (m n - 1) * (m n).factorial := Nat.mul_le_mul_right _ hp_pow
  · exact fun n ↦ ⟨(hX_spec n).1, card_largeDiamGenFinset_le_three (m n) (p n)⟩
  · intro n
    exact ⟨(hX_spec n).2.1, closure_largeDiamGenFinset_eq_top (hm n)⟩
  · exact fun n ↦ (hX_spec n).2.2
  · intro n
    have hm_nn : (0 : ℝ) ≤ (m n : ℝ) := Nat.cast_nonneg (m n)
    have hp_le_expm : (p n : ℝ) ≤ Real.exp (m n : ℝ) :=
      (hp_le_exp2r n).trans (Real.exp_le_exp.mpr (by nlinarith))
    have hpow_le : (((p n) ^ (m n - 1) : ℕ) : ℝ) ≤ Real.exp ((m n : ℝ) ^ 2) := by
      rw [Nat.cast_pow]
      calc
        (p n : ℝ) ^ (m n - 1) ≤ (Real.exp (m n : ℝ)) ^ (m n - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg (p n)) hp_le_expm (m n - 1)
        _ = Real.exp (((m n - 1 : ℕ) : ℝ) * (m n : ℝ)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((m n : ℝ) ^ 2) := by
              refine Real.exp_le_exp.mpr ?_
              have hsub : ((m n - 1 : ℕ) : ℝ) ≤ (m n : ℝ) := by exact_mod_cast Nat.sub_le (m n) 1
              nlinarith
    have hfac_le : ((m n).factorial : ℝ) ≤ Real.exp ((m n : ℝ) ^ 2) := by
      have h1 : ((m n).factorial : ℝ) ≤ ((m n : ℝ)) ^ (m n) := by
        exact_mod_cast nat_factorial_le_pow (m n)
      have hm_le_exp : (m n : ℝ) ≤ Real.exp (m n : ℝ) := by
        linarith [Real.add_one_le_exp (m n : ℝ)]
      calc
        ((m n).factorial : ℝ) ≤ (m n : ℝ) ^ (m n) := h1
        _ ≤ (Real.exp (m n : ℝ)) ^ (m n) := pow_le_pow_left₀ hm_nn hm_le_exp (m n)
        _ = Real.exp ((m n : ℝ) * (m n : ℝ)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp ((m n : ℝ) ^ 2) := by ring_nf
    have hcard_pos : 0 < (Nat.card (EberhardSabatiniGroup (m n) (p n)) : ℝ) := by
      rw [Nat.card_eq_fintype_card]
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hcard_le :
        (Nat.card (EberhardSabatiniGroup (m n) (p n)) : ℝ) ≤ Real.exp (2 * (m n : ℝ) ^ 2) := by
      rw [Nat.card_eq_fintype_card,
        card_eberhardSabatiniGroup (by have := hm n; omega : 1 ≤ m n), Nat.cast_mul]
      calc
        (((p n) ^ (m n - 1) : ℕ) : ℝ) * ((m n).factorial : ℝ)
            ≤ Real.exp ((m n : ℝ) ^ 2) * Real.exp ((m n : ℝ) ^ 2) :=
              mul_le_mul hpow_le hfac_le (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 * (m n : ℝ) ^ 2) := by rw [← Real.exp_add]; ring_nf
    have hlog_le :
        Real.log (Nat.card (EberhardSabatiniGroup (m n) (p n)) : ℝ) ≤ 2 * (m n : ℝ) ^ 2 :=
      (Real.log_le_log hcard_pos hcard_le).trans_eq (Real.log_exp _)
    have hsqrt_le :
        Real.sqrt (Real.log (Nat.card (EberhardSabatiniGroup (m n) (p n)) : ℝ)) ≤
          Real.sqrt 2 * (m n : ℝ) := by
      calc
        Real.sqrt (Real.log (Nat.card (EberhardSabatiniGroup (m n) (p n)) : ℝ))
            ≤ Real.sqrt (2 * (m n : ℝ) ^ 2) := Real.sqrt_le_sqrt hlog_le
        _ = Real.sqrt 2 * Real.sqrt ((m n : ℝ) ^ 2) := Real.sqrt_mul two_pos.le _
        _ = Real.sqrt 2 * (m n : ℝ) := by rw [Real.sqrt_sq hm_nn]
    have harg_le :
        δ * Real.sqrt (Real.log (Nat.card (EberhardSabatiniGroup (m n) (p n)) : ℝ)) ≤
          r * (m n : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le hδ_pos.le
      have hsimp : δ * (Real.sqrt 2 * (m n : ℝ)) = r * (m n : ℝ) / 2 := by
        dsimp only [δ]
        have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        field_simp [hsqrt2_ne]
      exact hmul.trans_eq hsimp
    let E : ℝ := Real.exp (r * (m n : ℝ) / 2)
    have hE_ge3 : 3 ≤ E := hexp_half_ge3 n
    have hEE : E * E = Real.exp (r * (m n : ℝ)) := by
      dsimp only [E]; rw [← Real.exp_add]; ring_nf
    have h2E_lt_p : 2 * E + 1 < (p n : ℝ) := by
      have h1 : 2 * E + 1 ≤ E * E := by nlinarith
      exact (h1.trans_eq hEE).trans_lt (hp_gt_exp n)
    have hp_div_nat : p n ≤ 2 * (p n / 2) + 1 := by omega
    have hp_div_real : (p n : ℝ) ≤ 2 * ((p n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hp_div_nat
    have hE_le_half_p : E ≤ ((p n / 2 : ℕ) : ℝ) := by linarith
    have hdiam_nat := half_prime_le_diam_largeDiamGenFinset (p := p n) (hm n)
    have hdiam_real :
        ((p n / 2 : ℕ) : ℝ) ≤
          ((cayleyMultigraph (EberhardSabatiniGroup (m n) (p n))
            (largeDiamGenFinset (m n) (p n) :
              Set (EberhardSabatiniGroup (m n) (p n)))).diam : ℝ) := by
      exact_mod_cast hdiam_nat
    exact (Real.exp_le_exp.mpr harg_le).trans (hE_le_half_p.trans hdiam_real)

/-- **Eberhard–Sabatini Expanding Groups with Large Diameter**: there exist
constants `δ, ε > 0` and a sequence of finite groups `(G_n)_{n ≥ 1}` with `|G_n| → ∞` admitting
bounded-size generating sets `X_n, Y_n ⊆ G_n` such that (a) `Cay(G_n, X_n)` are `ε`-expander graphs
and (b) `diam(Cay(G_n, Y_n)) ≥ exp(δ √(log |G_n|))`. -/
theorem eberhardSabatini_expanding_groups_large_diameter :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∃ (G : ℕ → Type) (_ : ∀ n, Group (G n)) (_ : ∀ n, Finite (G n))
        (L : ℕ) (X Y : ∀ n, Finset (G n)),
        Filter.Tendsto (fun n ↦ Nat.card (G n)) Filter.atTop Filter.atTop ∧
        (∀ n, 1 ≤ n → (X n).card ≤ L ∧ (Y n).card ≤ L) ∧
        (∀ n, 1 ≤ n →
          Subgroup.closure (X n : Set (G n)) = ⊤ ∧
          Subgroup.closure (Y n : Set (G n)) = ⊤) ∧
        (∀ n, 1 ≤ n →
          (cayleyMultigraph (G n) (X n : Set (G n))).IsExpander ε) ∧
        (∀ n, 1 ≤ n →
          Real.exp (δ * Real.sqrt (Real.log (Nat.card (G n) : ℝ))) ≤
            ((cayleyMultigraph (G n) (Y n : Set (G n))).diam : ℝ)) := by
  obtain ⟨δ, ε, L₀, m, p, hm, _, X, hδ, hε, _, htend, hcard, hgen, hexp, hdiam⟩ :=
    eberhardSabatini_explicit_family
  refine ⟨δ, ε, hδ, hε, fun n ↦ EberhardSabatiniGroup (m n) (p n), inferInstance, inferInstance,
    max L₀ 3, X, fun n ↦ largeDiamGenFinset (m n) (p n), htend, ?_, ?_, ?_, ?_⟩
  · exact fun n _ ↦ ⟨(hcard n).1.trans (le_max_left L₀ 3), (hcard n).2.trans (le_max_right L₀ 3)⟩
  · exact fun n _ ↦ hgen n
  · exact fun n _ ↦ hexp n
  · exact fun n _ ↦ hdiam n

/-! ### Logarithmic Diameter of Expanders and Negative Question Resolutions -/

private noncomputable def closedNhood (Γ : TauCeti.SerreGraph.{u, v}) [Fintype Γ.V] [Fintype Γ.E]
    (A : Finset Γ.V) : Finset Γ.V := by
  classical
  exact Finset.univ.filter fun y ↦ y ∈ A ∨ ∃ e : Γ.E, Γ.src e ∈ A ∧ Γ.tgt e = y

private lemma mem_closedNhood_iff {Γ : TauCeti.SerreGraph.{u, v}} [Fintype Γ.V] [Fintype Γ.E]
    {A : Finset Γ.V} {y : Γ.V} :
    y ∈ closedNhood Γ A ↔ y ∈ A ∨ ∃ e : Γ.E, Γ.src e ∈ A ∧ Γ.tgt e = y := by
  classical simp [closedNhood]

private lemma subset_closedNhood (Γ : TauCeti.SerreGraph.{u, v}) [Fintype Γ.V] [Fintype Γ.E]
    (A : Finset Γ.V) : A ⊆ closedNhood Γ A :=
  fun _ hy ↦ mem_closedNhood_iff.mpr (Or.inl hy)

private lemma vertex_expansion_of_isExpander {Γ : TauCeti.SerreGraph.{u, v}}
    [Fintype Γ.V] [Fintype Γ.E] [Nontrivial Γ.V] {d : ℕ} (hd : 1 ≤ d)
    (hreg : Γ.IsRegularOfDegree d) {ε : ℝ} (hexp : Γ.IsExpander ε)
    {A : Finset Γ.V} (hA_ne : A.Nonempty) (hN_le : 2 * (closedNhood Γ A).card ≤ Fintype.card Γ.V) :
    (1 + ε) * (A.card : ℝ) ≤ ((closedNhood Γ A).card : ℝ) := by
  classical
  let B : Finset Γ.V := closedNhood Γ A
  let C : Finset Γ.V := Finset.univ \ B
  let D : Finset Γ.V := B \ A
  have hAB : A ⊆ B := subset_closedNhood Γ A
  have hB_card : B.card = A.card + D.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hAB
    dsimp only [D]; omega
  have hC_card : C.card = Fintype.card Γ.V - B.card := by simp [C, Finset.card_sdiff]
  let a : ℕ := A.card
  let c : ℕ := C.card
  have ha_pos : 1 ≤ a := hA_ne.card_pos
  have ha_le_c : a ≤ c := by
    have : a ≤ B.card := Finset.card_le_card hAB
    dsimp only [a, c, B] at *; omega
  have hc_pos : 1 ≤ c := ha_pos.trans ha_le_c
  let g : Γ.V → ℝ := fun v ↦ if v ∈ A then (c : ℝ) else if v ∈ C then -(a : ℝ) else 0
  have hAC_disj : Disjoint A C :=
    Finset.disjoint_left.mpr fun v hvA hvC ↦ (Finset.mem_sdiff.mp hvC).2 (hAB hvA)
  have hsplit : (Finset.univ : Finset Γ.V) = (A ∪ C) ∪ D := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, B, C, D, true_iff]
    by_cases hvB : v ∈ closedNhood Γ A
    · by_cases hvA : v ∈ A <;> simp [hvB, hvA]
    · simp [hvB]
  have hACD_disj : Disjoint (A ∪ C) D := by
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_left.mpr fun v hvA hvD ↦ (Finset.mem_sdiff.mp hvD).2 hvA,
      Finset.disjoint_left.mpr fun v hvC hvD ↦ (Finset.mem_sdiff.mp hvC).2
        (Finset.mem_sdiff.mp hvD).1⟩
  have hsum_g : ∑ v : Γ.V, g v = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun _ _ h ↦ absurd (Finset.mem_univ _) h),
      hsplit, Finset.sum_union hACD_disj, Finset.sum_union hAC_disj]
    have hA_sum : ∑ v ∈ A, g v = (a : ℝ) * (c : ℝ) := by
      have h1 : ∑ v ∈ A, g v = ∑ _v ∈ A, (c : ℝ) :=
        Finset.sum_congr rfl fun v hv ↦ by simp [g, hv]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    have hC_sum : ∑ v ∈ C, g v = (c : ℝ) * (-(a : ℝ)) := by
      have h1 : ∑ v ∈ C, g v = ∑ _v ∈ C, (-(a : ℝ)) :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hvA : v ∉ A := Finset.disjoint_right.mp hAC_disj hv
          simp [g, hvA, hv]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    have hD_sum : ∑ v ∈ D, g v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
        have hvC : v ∉ C := fun hvC ↦ (Finset.mem_sdiff.mp hvC).2 (Finset.mem_sdiff.mp hv).1
        simp [g, hvA, hvC]
    rw [hA_sum, hC_sum, hD_sum]; ring
  let S : ℝ := (a : ℝ) * (c : ℝ) * ((a : ℝ) + (c : ℝ))
  have hS_pos : 0 < S :=
    mul_pos (mul_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hc_pos))
      (add_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hc_pos))
  have hnorm_g_sq : ∑ v : Γ.V, (g v) ^ 2 = S := by
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun _ _ h ↦ absurd (Finset.mem_univ _) h),
      hsplit, Finset.sum_union hACD_disj, Finset.sum_union hAC_disj]
    have hA_sq : ∑ v ∈ A, (g v) ^ 2 = (a : ℝ) * (c : ℝ) ^ 2 := by
      have h1 : ∑ v ∈ A, (g v) ^ 2 = ∑ _v ∈ A, (c : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun v hv ↦ by simp [g, hv]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    have hC_sq : ∑ v ∈ C, (g v) ^ 2 = (c : ℝ) * (a : ℝ) ^ 2 := by
      have h1 : ∑ v ∈ C, (g v) ^ 2 = ∑ _v ∈ C, (a : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hvA : v ∉ A := Finset.disjoint_right.mp hAC_disj hv
          simp [g, hvA, hv]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    have hD_sq : ∑ v ∈ D, (g v) ^ 2 = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
        have hvC : v ∉ C := fun hvC ↦ (Finset.mem_sdiff.mp hvC).2 (Finset.mem_sdiff.mp hv).1
        simp [g, hvA, hvC]
    rw [hA_sq, hC_sq, hD_sq]; dsimp only [S]; ring
  let f : Γ.V → ℂ := fun v ↦ (((Real.sqrt S)⁻¹ * g v : ℝ) : ℂ)
  have hf_sum : ∑ v : Γ.V, f v = 0 := by
    simp only [f, ← Complex.ofReal_sum, ← Finset.mul_sum, hsum_g, mul_zero, Complex.ofReal_zero]
  have hf_norm : ∑ v : Γ.V, ‖f v‖ ^ 2 = 1 := by
    have hterm (v : Γ.V) : ‖f v‖ ^ 2 = S⁻¹ * (g v) ^ 2 := by
      simp [f, Complex.norm_real, mul_pow, inv_pow, Real.sq_sqrt hS_pos.le, sq_abs]
    simp_rw [hterm, ← Finset.mul_sum, hnorm_g_sq]; exact inv_mul_cancel₀ hS_pos.ne'
  have hno_AC (e : Γ.E) : ¬ (Γ.src e ∈ A ∧ Γ.tgt e ∈ C) := fun ⟨hs, ht⟩ ↦
    (Finset.mem_sdiff.mp ht).2 (mem_closedNhood_iff.mpr (Or.inr ⟨e, hs, rfl⟩))
  have hno_CA (e : Γ.E) : ¬ (Γ.src e ∈ C ∧ Γ.tgt e ∈ A) := fun ⟨hs, ht⟩ ↦
    hno_AC (Γ.rev e) ⟨by simpa using ht, by simpa using hs⟩
  have ha_le_cR : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast ha_le_c
  have hedge_g (e : Γ.E) :
      (g (Γ.tgt e) - g (Γ.src e)) ^ 2 ≤
        (if Γ.src e ∈ D then (c : ℝ) ^ 2 else 0) +
          (if Γ.tgt e ∈ D then (c : ℝ) ^ 2 else 0) := by
    have hmem (v : Γ.V) : v ∈ A ∨ v ∈ C ∨ v ∈ D := by
      by_cases hvB : v ∈ B
      · by_cases hvA : v ∈ A
        · exact Or.inl hvA
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hvB, hvA⟩))
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩))
    rcases hmem (Γ.src e) with hsA | hsC | hsD <;>
      rcases hmem (Γ.tgt e) with htA | htC | htD
    · simp only [g, hsA, htA, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      split_ifs <;> exact add_nonneg (by first | exact sq_nonneg _ | exact le_rfl)
        (by first | exact sq_nonneg _ | exact le_rfl)
    · exact False.elim (hno_AC e ⟨hsA, htC⟩)
    · have htA' : Γ.tgt e ∉ A := (Finset.mem_sdiff.mp htD).2
      have htC' : Γ.tgt e ∉ C := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp htD).1
      simp only [g, hsA, htA', htC', htD, ↓reduceIte, zero_sub, neg_sq]
      split_ifs <;> linarith [sq_nonneg (c : ℝ)]
    · exact False.elim (hno_CA e ⟨hsC, htA⟩)
    · have hsA' : Γ.src e ∉ A := Finset.disjoint_right.mp hAC_disj hsC
      have htA' : Γ.tgt e ∉ A := Finset.disjoint_right.mp hAC_disj htC
      simp only [g, hsA', htA', hsC, htC, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      split_ifs <;> exact add_nonneg (by first | exact sq_nonneg _ | exact le_rfl)
        (by first | exact sq_nonneg _ | exact le_rfl)
    · have hsA' : Γ.src e ∉ A := Finset.disjoint_right.mp hAC_disj hsC
      have htA' : Γ.tgt e ∉ A := (Finset.mem_sdiff.mp htD).2
      have htC' : Γ.tgt e ∉ C := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp htD).1
      simp only [g, hsA', htA', hsC, htC', htD, ↓reduceIte, zero_sub, neg_sq]
      split_ifs <;>
        nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) c, sq_nonneg (c : ℝ)]
    · have hsA' : Γ.src e ∉ A := (Finset.mem_sdiff.mp hsD).2
      have hsC' : Γ.src e ∉ C := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hsD).1
      simp only [g, hsA', hsC', htA, hsD, ↓reduceIte, sub_zero]
      split_ifs <;> linarith [sq_nonneg (c : ℝ)]
    · have hsA' : Γ.src e ∉ A := (Finset.mem_sdiff.mp hsD).2
      have hsC' : Γ.src e ∉ C := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hsD).1
      have htA' : Γ.tgt e ∉ A := Finset.disjoint_right.mp hAC_disj htC
      simp only [g, hsA', hsC', htA', htC, hsD, ↓reduceIte, sub_zero, neg_sq]
      split_ifs <;>
        nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) c, sq_nonneg (c : ℝ)]
    · have hsA' : Γ.src e ∉ A := (Finset.mem_sdiff.mp hsD).2
      have hsC' : Γ.src e ∉ C := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hsD).1
      have htA' : Γ.tgt e ∉ A := (Finset.mem_sdiff.mp htD).2
      have htC' : Γ.tgt e ∉ C := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp htD).1
      simp only [g, hsA', hsC', htA', htC', hsD, htD, ↓reduceIte, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum_srcD :
      (∑ e : Γ.E, if Γ.src e ∈ D then (c : ℝ) ^ 2 else 0) =
        (d : ℝ) * (D.card : ℝ) * (c : ℝ) ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Finset.card_eq_sum_card_fiberwise (f := Γ.src)
        (s := Finset.univ.filter fun e : Γ.E ↦ Γ.src e ∈ D) (t := D)
        (fun _ he ↦ (Finset.mem_filter.mp he).2)]
    have hfib : ∀ y ∈ D,
        ((Finset.univ.filter fun e : Γ.E ↦ Γ.src e ∈ D).filter fun e ↦ Γ.src e = y).card = d :=
      fun y hy ↦ by
        have heq :
            ((Finset.univ.filter fun e : Γ.E ↦ Γ.src e ∈ D).filter fun e ↦ Γ.src e = y) =
              Finset.univ.filter fun e : Γ.E ↦ Γ.src e = y := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hy, h⟩⟩
        rw [heq, ← TauCeti.SerreGraph.outDegree_eq_card_filter Γ y,
          (TauCeti.SerreGraph.isRegularOfDegree_iff.mp hreg).2 y]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Nat.cast_mul]; ring
  have hsum_tgtD :
      (∑ e : Γ.E, if Γ.tgt e ∈ D then (c : ℝ) ^ 2 else 0) =
        (d : ℝ) * (D.card : ℝ) * (c : ℝ) ^ 2 := by
    let revE : Γ.E ≃ Γ.E := ⟨Γ.rev, Γ.rev, Γ.rev_rev, Γ.rev_rev⟩
    rw [← Equiv.sum_comp revE (fun e ↦ if Γ.tgt e ∈ D then (c : ℝ) ^ 2 else 0)]
    simpa [revE] using hsum_srcD
  have hdir_g :
      ∑ e : Γ.E, (g (Γ.tgt e) - g (Γ.src e)) ^ 2 ≤
        2 * (d : ℝ) * (D.card : ℝ) * (c : ℝ) ^ 2 := by
    calc
      ∑ e : Γ.E, (g (Γ.tgt e) - g (Γ.src e)) ^ 2
          ≤ ∑ e : Γ.E,
              ((if Γ.src e ∈ D then (c : ℝ) ^ 2 else 0) +
                (if Γ.tgt e ∈ D then (c : ℝ) ^ 2 else 0)) :=
            Finset.sum_le_sum fun e _ ↦ hedge_g e
      _ = (∑ e : Γ.E, if Γ.src e ∈ D then (c : ℝ) ^ 2 else 0) +
            (∑ e : Γ.E, if Γ.tgt e ∈ D then (c : ℝ) ^ 2 else 0) := Finset.sum_add_distrib
      _ = 2 * (d : ℝ) * (D.card : ℝ) * (c : ℝ) ^ 2 := by rw [hsum_srcD, hsum_tgtD]; ring
  have hdir_f :
      ∑ e : Γ.E, ‖f (Γ.tgt e) - f (Γ.src e)‖ ^ 2 ≤
        S⁻¹ * (2 * (d : ℝ) * (D.card : ℝ) * (c : ℝ) ^ 2) := by
    have hterm (e : Γ.E) :
        ‖f (Γ.tgt e) - f (Γ.src e)‖ ^ 2 = S⁻¹ * (g (Γ.tgt e) - g (Γ.src e)) ^ 2 := by
      have hsub : f (Γ.tgt e) - f (Γ.src e) =
          (((Real.sqrt S)⁻¹ * (g (Γ.tgt e) - g (Γ.src e)) : ℝ) : ℂ) := by
        simp only [f, Complex.ofReal_sub, Complex.ofReal_mul]; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt hS_pos.le]
    simp_rw [hterm, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hdir_g (inv_nonneg.mpr hS_pos.le)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hspec_le :
      ε ≤ (2 * (d : ℝ))⁻¹ * ∑ e : Γ.E, ‖f (Γ.tgt e) - f (Γ.src e)‖ ^ 2 := by
    have hexp' : ε ≤ Γ.spectralGap := TauCeti.SerreGraph.isExpander_iff.mp hexp
    rw [TauCeti.SerreGraph.spectralGap_eq_sInf_dirichlet (by omega : 0 < d) hreg] at hexp'
    let S_dir : Set ℝ :=
      {r : ℝ | ∃ h : Γ.V → ℂ, (∑ u : Γ.V, h u = 0) ∧ (∑ u : Γ.V, ‖h u‖ ^ 2 = 1) ∧
        r = (2 * (d : ℝ))⁻¹ * ∑ e : Γ.E, ‖h (Γ.tgt e) - h (Γ.src e)‖ ^ 2}
    have hbdd : BddBelow S_dir := ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
    exact hexp'.trans (csInf_le hbdd ⟨f, hf_sum, hf_norm, rfl⟩)
  have h2dS_pos : 0 < 2 * (d : ℝ) * S := mul_pos (mul_pos two_pos hd_pos) hS_pos
  have hmul_ineq :
      ε * (2 * (d : ℝ) * S) ≤ 2 * (d : ℝ) * (D.card : ℝ) * (c : ℝ) ^ 2 := by
    have h1 := hspec_le.trans (mul_le_mul_of_nonneg_left hdir_f (by positivity))
    have h2 := mul_le_mul_of_nonneg_right h1 h2dS_pos.le
    have h2d_ne : 2 * (d : ℝ) ≠ 0 := (mul_pos two_pos hd_pos).ne'
    have hS_ne : S ≠ 0 := hS_pos.ne'
    have hsimp :
        (2 * (d : ℝ))⁻¹ * (S⁻¹ * (2 * (d : ℝ) * (D.card : ℝ) * (c : ℝ) ^ 2)) *
          (2 * (d : ℝ) * S) = 2 * (d : ℝ) * (D.card : ℝ) * (c : ℝ) ^ 2 := by
      calc
        (2 * (d : ℝ))⁻¹ * (S⁻¹ * (2 * (d : ℝ) * (D.card : ℝ) * (c : ℝ) ^ 2)) *
            (2 * (d : ℝ) * S)
            = ((2 * (d : ℝ))⁻¹ * (2 * (d : ℝ))) * (S⁻¹ * S) *
                (2 * (d : ℝ) * (D.card : ℝ) * (c : ℝ) ^ 2) := by ring
        _ = 2 * (d : ℝ) * (D.card : ℝ) * (c : ℝ) ^ 2 := by
              rw [inv_mul_cancel₀ h2d_ne, inv_mul_cancel₀ hS_ne, one_mul, one_mul]
    exact h2.trans_eq hsimp
  have hc_posR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
  have ha_posR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
  have hD_nn : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
  have hfac_cancel :
      (2 * (d : ℝ) * (c : ℝ)) * (ε * (a : ℝ) * ((a : ℝ) + (c : ℝ))) ≤
        (2 * (d : ℝ) * (c : ℝ)) * ((D.card : ℝ) * (c : ℝ)) := by
    calc
      (2 * (d : ℝ) * (c : ℝ)) * (ε * (a : ℝ) * ((a : ℝ) + (c : ℝ)))
          = ε * (2 * (d : ℝ) * S) := by dsimp only [S]; ring
      _ ≤ 2 * (d : ℝ) * (D.card : ℝ) * (c : ℝ) ^ 2 := hmul_ineq
      _ = (2 * (d : ℝ) * (c : ℝ)) * ((D.card : ℝ) * (c : ℝ)) := by ring
  have hstep1 : ε * (a : ℝ) * ((a : ℝ) + (c : ℝ)) ≤ (D.card : ℝ) * (c : ℝ) :=
    le_of_mul_le_mul_left hfac_cancel (mul_pos (mul_pos two_pos hd_pos) hc_posR)
  have hstep2 : (D.card : ℝ) * (c : ℝ) ≤ (D.card : ℝ) * ((a : ℝ) + (c : ℝ)) := by
    nlinarith
  have hstep3 : ε * (a : ℝ) ≤ (D.card : ℝ) :=
    le_of_mul_le_mul_right (hstep1.trans hstep2) (add_pos ha_posR hc_posR)
  have hB_cast : (B.card : ℝ) = (a : ℝ) + (D.card : ℝ) := by exact_mod_cast hB_card
  change (1 + ε) * (a : ℝ) ≤ (B.card : ℝ)
  linarith

private noncomputable def closedBall (Γ : TauCeti.SerreGraph.{u, v}) [Fintype Γ.V]
    (x : Γ.V) (r : ℕ) : Finset Γ.V := by
  classical
  exact Finset.univ.filter fun y ↦ Γ.dist x y ≤ r

private lemma mem_closedBall_iff {Γ : TauCeti.SerreGraph.{u, v}} [Fintype Γ.V]
    {x y : Γ.V} {r : ℕ} :
    y ∈ closedBall Γ x r ↔ Γ.dist x y ≤ r := by
  classical simp [closedBall]

private lemma self_mem_closedBall (Γ : TauCeti.SerreGraph.{u, v}) [Fintype Γ.V]
    (x : Γ.V) (r : ℕ) :
    x ∈ closedBall Γ x r :=
  mem_closedBall_iff.mpr (by simp)

private lemma closedBall_mono (Γ : TauCeti.SerreGraph.{u, v}) [Fintype Γ.V]
    (x : Γ.V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    closedBall Γ x r₁ ⊆ closedBall Γ x r₂ :=
  fun _ hy ↦ mem_closedBall_iff.mpr ((mem_closedBall_iff.mp hy).trans hr)

private lemma closedNhood_closedBall_subset {Γ : TauCeti.SerreGraph.{u, v}}
    [Fintype Γ.V] [Fintype Γ.E] (hconn : Γ.Connected) (x : Γ.V) (k : ℕ) :
    closedNhood Γ (closedBall Γ x k) ⊆ closedBall Γ x (k + 1) := by
  intro y hy
  rw [mem_closedNhood_iff] at hy
  rw [mem_closedBall_iff]
  rcases hy with hyk | ⟨e, hsrc, rfl⟩
  · exact (mem_closedBall_iff.mp hyk).trans (Nat.le_succ k)
  · have hpx : Nonempty (Γ.Path x (Γ.src e)) :=
      (Γ.preconnected_iff.mp (Γ.connected_iff.mp hconn).2) x (Γ.src e)
    have hpe : Nonempty (Γ.Path (Γ.src e) (Γ.tgt e)) := ⟨(Γ.dart e).toPath⟩
    have htri := TauCeti.SerreGraph.dist_triangle hpx hpe
    have hstep := TauCeti.SerreGraph.dist_src_tgt_le_one e
    have hdk := mem_closedBall_iff.mp hsrc
    omega

/-- **Logarithmic Diameter of Expander Graphs** (Section 2 remark, `exp-diambound.tex:217`):
for any finite `d`-regular (`1 ≤ d`) `ε`-expander (`0 < ε`) Serre multigraph `Γ`,
`diam(Γ) ≤ 2 log |V(Γ)| / log(1 + ε) + 2`. -/
theorem diam_le_log_of_isExpander {Γ : TauCeti.SerreGraph.{u, v}} [Fintype Γ.V]
    {d : ℕ} (hd : 1 ≤ d) (hreg : Γ.IsRegularOfDegree d) {ε : ℝ} (hε : 0 < ε)
    (hexp : Γ.IsExpander ε) :
    (Γ.diam : ℝ) ≤ 2 * Real.log (Fintype.card Γ.V : ℝ) / Real.log (1 + ε) + 2 := by
  classical
  have _ : Finite Γ.E := (TauCeti.SerreGraph.isRegularOfDegree_iff.mp hreg).1
  let _ := Fintype.ofFinite Γ.E
  have hlog1e_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  by_cases hcard1 : Fintype.card Γ.V ≤ 1
  · have : Subsingleton Γ.V := Fintype.card_le_one_iff_subsingleton.mp hcard1
    have hdiam0 : Γ.diam = 0 :=
      Nat.le_zero.mp (TauCeti.SerreGraph.diam_le_iff.mpr fun u v ↦ by
        rw [Subsingleton.elim u v, TauCeti.SerreGraph.dist_self])
    rw [hdiam0, Nat.cast_zero]
    have hlog_nn : 0 ≤ Real.log (Fintype.card Γ.V : ℝ) := by
      interval_cases h : Fintype.card Γ.V <;> simp
    have hdiv_nn : 0 ≤ 2 * Real.log (Fintype.card Γ.V : ℝ) / Real.log (1 + ε) :=
      div_nonneg (mul_nonneg (by norm_num) hlog_nn) hlog1e_pos.le
    linarith
  · have hcard2 : 2 ≤ Fintype.card Γ.V := by omega
    have : Nontrivial Γ.V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hgap_pos : 0 < Γ.spectralGap :=
      hε.trans_le (TauCeti.SerreGraph.isExpander_iff.mp hexp)
    have hconn : Γ.Connected := (TauCeti.SerreGraph.spectralGap_pos_iff_connected hreg).mp hgap_pos
    let L : ℝ := Real.log (Fintype.card Γ.V : ℝ) / Real.log (1 + ε)
    have hlogN_pos : 0 < Real.log (Fintype.card Γ.V : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < Fintype.card Γ.V by omega))
    have hL_nn : 0 ≤ L := div_nonneg hlogN_pos.le hlog1e_pos.le
    let r₀ : ℕ := Nat.floor L + 1
    have hball_gt : ∀ x : Γ.V, Fintype.card Γ.V < 2 * (closedBall Γ x r₀).card := by
      intro x
      by_contra hle
      have hr₀_le : 2 * (closedBall Γ x r₀).card ≤ Fintype.card Γ.V := by omega
      have hpow_le : ∀ k : ℕ, k ≤ r₀ → (1 + ε) ^ k ≤ ((closedBall Γ x k).card : ℝ) := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [pow_zero]
          have hpos : 1 ≤ (closedBall Γ x 0).card :=
            Finset.card_pos.mpr ⟨x, self_mem_closedBall Γ x 0⟩
          exact_mod_cast hpos
        | succ k ih =>
          intro hk1
          have hsub : closedNhood Γ (closedBall Γ x k) ⊆ closedBall Γ x r₀ :=
            (closedNhood_closedBall_subset hconn x k).trans (closedBall_mono Γ x hk1)
          have hN_le : 2 * (closedNhood Γ (closedBall Γ x k)).card ≤ Fintype.card Γ.V :=
            (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hr₀_le
          have hexp_ball :=
            vertex_expansion_of_isExpander hd hreg hexp ⟨x, self_mem_closedBall Γ x k⟩ hN_le
          have hnhood_le :
              ((closedNhood Γ (closedBall Γ x k)).card : ℝ) ≤
                ((closedBall Γ x (k + 1)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (closedNhood_closedBall_subset hconn x k)
          calc
            (1 + ε) ^ (k + 1) = (1 + ε) * (1 + ε) ^ k := pow_succ' (1 + ε) k
            _ ≤ (1 + ε) * ((closedBall Γ x k).card : ℝ) :=
                  mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
            _ ≤ ((closedNhood Γ (closedBall Γ x k)).card : ℝ) := hexp_ball
            _ ≤ ((closedBall Γ x (k + 1)).card : ℝ) := hnhood_le
      have hr₀_pow : (1 + ε) ^ r₀ ≤ (Fintype.card Γ.V : ℝ) :=
        (hpow_le r₀ le_rfl).trans (by exact_mod_cast Finset.card_le_univ (closedBall Γ x r₀))
      have hlog_pow :
          (r₀ : ℝ) * Real.log (1 + ε) ≤ Real.log (Fintype.card Γ.V : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos (by linarith) r₀) hr₀_pow
      have hr₀_le_L : (r₀ : ℝ) ≤ L := (le_div_iff₀ hlog1e_pos).mpr hlog_pow
      have hL_lt : L < (r₀ : ℝ) := by
        dsimp only [r₀]; push_cast; exact Nat.lt_floor_add_one L
      linarith
    have hdiam_le_nat : Γ.diam ≤ 2 * r₀ := by
      refine TauCeti.SerreGraph.diam_le_iff.mpr fun x y ↦ ?_
      have hinter_ne : ((closedBall Γ x r₀) ∩ (closedBall Γ y r₀)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hunion := Finset.card_union_add_card_inter (closedBall Γ x r₀) (closedBall Γ y r₀)
        rw [hemp, Finset.card_empty, add_zero] at hunion
        have hle_univ := Finset.card_le_univ (closedBall Γ x r₀ ∪ closedBall Γ y r₀)
        have hx := hball_gt x
        have hy := hball_gt y
        omega
      obtain ⟨z, hz⟩ := hinter_ne
      obtain ⟨hzx, hzy⟩ := Finset.mem_inter.mp hz
      have hpxz : Nonempty (Γ.Path x z) :=
        (Γ.preconnected_iff.mp (Γ.connected_iff.mp hconn).2) x z
      have hpzy : Nonempty (Γ.Path z y) :=
        (Γ.preconnected_iff.mp (Γ.connected_iff.mp hconn).2) z y
      have htri := TauCeti.SerreGraph.dist_triangle hpxz hpzy
      have hdx := mem_closedBall_iff.mp hzx
      have hdy : Γ.dist z y ≤ r₀ := by
        rw [TauCeti.SerreGraph.dist_comm]
        exact mem_closedBall_iff.mp hzy
      omega
    have hdiam_real : (Γ.diam : ℝ) ≤ 2 * (r₀ : ℝ) := by exact_mod_cast hdiam_le_nat
    have hfloor_le : (Nat.floor L : ℝ) ≤ L := Nat.floor_le hL_nn
    have hr₀_real : (r₀ : ℝ) ≤ L + 1 := by
      dsimp only [r₀]; push_cast; linarith
    have hmul_div :
        2 * Real.log (Fintype.card Γ.V : ℝ) / Real.log (1 + ε) = 2 * L :=
      mul_div_assoc _ _ _
    linarith

private lemma not_exists_rpow_log_ge_exp_sqrt_log {f : ℕ → ℝ}
    (htend : Filter.Tendsto f Filter.atTop Filter.atTop) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ C : ℝ, ∀ n, 1 ≤ n →
      Real.exp (δ * Real.sqrt (Real.log (f n))) ≤ C * (Real.log (f n)) ^ C := by
  rintro ⟨C, hbound⟩
  by_cases hC : 0 < C
  · let u : ℕ → ℝ := fun n ↦ Real.sqrt (Real.log (f n))
    have hu_tend : Filter.Tendsto u Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp htend)
    have hlo := (isLittleO_rpow_exp_pos_mul_atTop (2 * C) hδ).def
      (inv_pos.mpr (by positivity : 0 < 2 * C))
    have hev_u : ∀ᶠ n in Filter.atTop,
        ‖u n ^ (2 * C)‖ ≤ (2 * C)⁻¹ * ‖Real.exp (δ * u n)‖ :=
      hu_tend.eventually hlo
    have hev_ge1 : ∀ᶠ n in Filter.atTop, (1 : ℝ) ≤ u n :=
      hu_tend.eventually (Filter.eventually_ge_atTop 1)
    have hev_n1 : ∀ᶠ n in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
    obtain ⟨n, hn1, hu1, hlo_n⟩ := (hev_n1.and (hev_ge1.and hev_u)).exists
    have hlog_nn : 0 ≤ Real.log (f n) := by
      by_contra hneg
      have hu0 : u n = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hneg)
      linarith
    have hlog_eq : Real.log (f n) = u n ^ (2 : ℝ) := by
      dsimp only [u]
      rw [Real.rpow_two, Real.sq_sqrt hlog_nn]
    have hu_pos : 0 < u n := lt_of_lt_of_le zero_lt_one hu1
    have hrpow_eq : (Real.log (f n)) ^ C = u n ^ (2 * C) := by
      rw [hlog_eq, ← Real.rpow_mul hu_pos.le]
    have hrpow_nn : 0 ≤ u n ^ (2 * C) := Real.rpow_nonneg hu_pos.le _
    have hexp_pos : 0 < Real.exp (δ * u n) := Real.exp_pos _
    rw [Real.norm_of_nonneg hrpow_nn, Real.norm_of_nonneg hexp_pos.le] at hlo_n
    have hC_mul : C * (Real.log (f n)) ^ C ≤ (1 / 2) * Real.exp (δ * u n) := by
      rw [hrpow_eq]
      have h1 := mul_le_mul_of_nonneg_left hlo_n hC.le
      have hC_ne : C ≠ 0 := hC.ne'
      have hsimp : C * ((2 * C)⁻¹ * Real.exp (δ * u n)) = (1 / 2) * Real.exp (δ * u n) := by
        field_simp [hC_ne]
      exact h1.trans_eq hsimp
    have hbd_n := hbound n hn1
    dsimp only [u] at hC_mul hexp_pos
    linarith
  · have hCle : C ≤ 0 := le_of_not_gt hC
    have hev_n1 : ∀ᶠ n in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
    have hev_f2 : ∀ᶠ n in Filter.atTop, 2 ≤ f n :=
      htend.eventually (Filter.eventually_ge_atTop 2)
    obtain ⟨n, hn1, hf2⟩ := (hev_n1.and hev_f2).exists
    have hlog_pos : 0 < Real.log (f n) := Real.log_pos (by linarith)
    have hrpow_pos : 0 < (Real.log (f n)) ^ C := Real.rpow_pos_of_pos hlog_pos C
    have hmul_le : C * (Real.log (f n)) ^ C ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hCle hrpow_pos.le
    have hexp_pos : 0 < Real.exp (δ * Real.sqrt (Real.log (f n))) := Real.exp_pos _
    have hbd_n := hbound n hn1
    linarith

/-- **Negative Resolution of Pyber & Szabó Question 23** (`\label{quesPS}`,
`exp-diambound.tex:131–138`): it is false that for every sequence of finite groups `(G_n)_{n ≥ 1}`
with `|G_n| → ∞` admitting bounded-size generating sets `(X_n)` such that `Cay(G_n, X_n)` are
expanders, every sequence of generating sets `(Y_n)` satisfies
`diam(Cay(G_n, Y_n)) ≤ C (log |G_n|)^C` for some constant `C : ℝ`. -/
theorem not_pyber_szabo_question_23 :
    ¬ ∀ (G : ℕ → Type) (_ : ∀ n, Group (G n)) (_ : ∀ n, Finite (G n))
        (ε : ℝ) (L : ℕ) (X : ∀ n, Finset (G n)),
        0 < ε →
        Filter.Tendsto (fun n ↦ Nat.card (G n)) Filter.atTop Filter.atTop →
        (∀ n, 1 ≤ n → (X n).card ≤ L) →
        (∀ n, 1 ≤ n → Subgroup.closure (X n : Set (G n)) = ⊤) →
        (∀ n, 1 ≤ n → (cayleyMultigraph (G n) (X n : Set (G n))).IsExpander ε) →
        ∀ (Y : ∀ n, Finset (G n)),
          (∀ n, 1 ≤ n → Subgroup.closure (Y n : Set (G n)) = ⊤) →
          ∃ C : ℝ, ∀ n, 1 ≤ n →
            ((cayleyMultigraph (G n) (Y n : Set (G n))).diam : ℝ) ≤
              C * (Real.log (Nat.card (G n) : ℝ)) ^ C := by
  intro hPS
  obtain ⟨δ, ε, hδ, hε, G, instG, instFin, L, X, Y, htend, hcard, hgen, hexp, hdiam⟩ :=
    eberhardSabatini_expanding_groups_large_diameter
  obtain ⟨C, hC_bd⟩ :=
    hPS G instG instFin ε L X hε htend (fun n hn ↦ (hcard n hn).1)
      (fun n hn ↦ (hgen n hn).1) hexp Y (fun n hn ↦ (hgen n hn).2)
  have htendR : Filter.Tendsto (fun n ↦ (Nat.card (G n) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp htend
  exact not_exists_rpow_log_ge_exp_sqrt_log htendR hδ
    ⟨C, fun n hn ↦ (hdiam n hn).trans (hC_bd n hn)⟩

/-- **Negative Resolution of Bajpai–Dona Question 5** (`exp-diambound.tex:140–143`):
polylogarithmic Cayley diameter with respect to bounded-size generating sets is not a group
property — there exist finite groups `(G_n)_{n ≥ 1}` with `|G_n| → ∞` and bounded-size
generating sets `X_n, Y_n` such that `diam(Cay(G_n, X_n))` is polylogarithmic in `|G_n|`
while `diam(Cay(G_n, Y_n))` is not bounded by `C (log |G_n|)^C` for any constant `C : ℝ`. -/
theorem not_bajpai_dona_question_5 :
    ¬ ∀ (G : ℕ → Type) (_ : ∀ n, Group (G n)) (_ : ∀ n, Finite (G n))
        (C₀ : ℝ) (L : ℕ) (X Y : ∀ n, Finset (G n)),
        0 < C₀ →
        Filter.Tendsto (fun n ↦ Nat.card (G n)) Filter.atTop Filter.atTop →
        (∀ n, 1 ≤ n → (X n).card ≤ L ∧ (Y n).card ≤ L) →
        (∀ n, 1 ≤ n →
          Subgroup.closure (X n : Set (G n)) = ⊤ ∧
          Subgroup.closure (Y n : Set (G n)) = ⊤) →
        (∀ n, 1 ≤ n →
          ((cayleyMultigraph (G n) (X n : Set (G n))).diam : ℝ) ≤
            C₀ * (Real.log (Nat.card (G n) : ℝ)) ^ C₀) →
        ∃ C : ℝ, ∀ n, 1 ≤ n →
          ((cayleyMultigraph (G n) (Y n : Set (G n))).diam : ℝ) ≤
            C * (Real.log (Nat.card (G n) : ℝ)) ^ C := by
  intro hBD
  obtain ⟨δ, ε, hδ, hε, G, instG, instFin, L, X, Y, htend, hcard, hgen, hexp, hdiam⟩ :=
    eberhardSabatini_expanding_groups_large_diameter
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_ge_atTop 3))
  let G' : ℕ → Type := fun n ↦ G (n + N₀)
  let instG' : ∀ n, Group (G' n) := fun n ↦ instG (n + N₀)
  let instFin' : ∀ n, Finite (G' n) := fun n ↦ instFin (n + N₀)
  let X' : ∀ n, Finset (G' n) := fun n ↦ X (n + N₀)
  let Y' : ∀ n, Finset (G' n) := fun n ↦ Y (n + N₀)
  have htend' : Filter.Tendsto (fun n ↦ Nat.card (G' n)) Filter.atTop Filter.atTop :=
    htend.comp (Filter.tendsto_add_atTop_nat N₀)
  have hlog1e_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  let C₀ : ℝ := max 1 (2 / Real.log (1 + ε) + 2)
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀_ge1
  have hdiamX' : ∀ n, 1 ≤ n →
      ((cayleyMultigraph (G' n) (X' n : Set (G' n))).diam : ℝ) ≤
        C₀ * (Real.log (Nat.card (G' n) : ℝ)) ^ C₀ := by
    intro n hn
    classical
    let k : ℕ := n + N₀
    have hk1 : 1 ≤ k := by omega
    have hk3 : 3 ≤ Nat.card (G k) := hN₀ k (Nat.le_add_left N₀ n)
    let _ := Fintype.ofFinite (G k)
    have hX_ne : (X k).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have htop := (hgen k hk1).1
      rw [hemp, Finset.coe_empty, Subgroup.closure_empty] at htop
      have h1 : Nat.card (G k) = 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
        refine ⟨1, fun g ↦ ?_⟩
        have hg : g ∈ (⊤ : Subgroup (G k)) := Subgroup.mem_top g
        rw [← htop, Subgroup.mem_bot] at hg
        exact hg
      omega
    have hd_pos : 1 ≤ 2 * (X k).card := by
      have := hX_ne.card_pos; omega
    have hreg := Group.isRegularOfDegree_cayleyMultigraph_coe (G k) (X k)
    have hlog_bd := diam_le_log_of_isExpander hd_pos hreg hε (hexp k hk1)
    have hcard_eq :
        Fintype.card (Group.cayleyMultigraph (G k) (X k : Set (G k))).V = Nat.card (G k) :=
      (Nat.card_eq_fintype_card).symm
    rw [hcard_eq] at hlog_bd
    have hlog_ge1 : 1 ≤ Real.log (Nat.card (G k) : ℝ) := by
      have hexp_sixth : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
        have hneg := Real.add_one_le_exp (-(1 / 6 : ℝ))
        have hmul : Real.exp (1 / 6 : ℝ) * Real.exp (-(1 / 6 : ℝ)) = 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 6 : ℝ)]
      have hexp1_le3 : Real.exp 1 ≤ 3 := by
        calc
          Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ (6 : ℕ) := by
            rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (6 / 5 : ℝ) ^ (6 : ℕ) :=
            pow_le_pow_left₀ (Real.exp_pos _).le hexp_sixth 6
          _ ≤ 3 := by norm_num
      have hexp1 : Real.exp 1 ≤ (Nat.card (G k) : ℝ) := by
        have h3 : (3 : ℝ) ≤ (Nat.card (G k) : ℝ) := by exact_mod_cast hk3
        linarith
      exact (Real.le_log_iff_exp_le (by positivity)).mpr hexp1
    have hpow_ge1 : 1 ≤ (Real.log (Nat.card (G k) : ℝ)) ^ C₀ :=
      Real.one_le_rpow hlog_ge1 hC₀_pos.le
    have hpow_ge_log : Real.log (Nat.card (G k) : ℝ) ≤ (Real.log (Nat.card (G k) : ℝ)) ^ C₀ := by
      calc
        Real.log (Nat.card (G k) : ℝ) = (Real.log (Nat.card (G k) : ℝ)) ^ (1 : ℝ) :=
          (Real.rpow_one _).symm
        _ ≤ (Real.log (Nat.card (G k) : ℝ)) ^ C₀ :=
          Real.rpow_le_rpow_of_exponent_le hlog_ge1 hC₀_ge1
    have hcoeff : 2 / Real.log (1 + ε) + 2 ≤ C₀ := le_max_right _ _
    have hlog_nn : 0 ≤ Real.log (Nat.card (G k) : ℝ) := zero_le_one.trans hlog_ge1
    have h1 :
        2 * Real.log (Nat.card (G k) : ℝ) / Real.log (1 + ε) + 2 ≤
          (2 / Real.log (1 + ε) + 2) * (Real.log (Nat.card (G k) : ℝ)) ^ C₀ := by
      have hdiv :
          2 * Real.log (Nat.card (G k) : ℝ) / Real.log (1 + ε) =
            (2 / Real.log (1 + ε)) * Real.log (Nat.card (G k) : ℝ) := by ring
      rw [hdiv]
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hlog1e_pos]
    have h2 :
        (2 / Real.log (1 + ε) + 2) * (Real.log (Nat.card (G k) : ℝ)) ^ C₀ ≤
          C₀ * (Real.log (Nat.card (G k) : ℝ)) ^ C₀ :=
      mul_le_mul_of_nonneg_right hcoeff (zero_le_one.trans hpow_ge1)
    exact hlog_bd.trans (h1.trans h2)
  obtain ⟨C, hC_bd⟩ :=
    hBD G' instG' instFin' C₀ L X' Y' hC₀_pos htend'
      (fun n _ ↦ hcard (n + N₀) (by omega))
      (fun n _ ↦ hgen (n + N₀) (by omega))
      hdiamX'
  have htendR' : Filter.Tendsto (fun n ↦ (Nat.card (G' n) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp htend'
  exact not_exists_rpow_log_ge_exp_sqrt_log htendR' hδ
    ⟨C, fun n _ ↦ (hdiam (n + N₀) (by omega)).trans (hC_bd n (by omega))⟩

end

end Papers.arxiv_2602_13582
