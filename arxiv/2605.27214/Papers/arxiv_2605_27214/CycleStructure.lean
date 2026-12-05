module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Caballero and Diego Villamizar, "On the cycle structure of the symmetric tensor power
of permutations", arXiv:2605.27214, https://arxiv.org/abs/2605.27214. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Papers.arxiv_2605_27214.Compositions
public import Papers.arxiv_2605_27214.SymTensorPower

import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.Partition

/-!
# Cycle Structure of the Symmetric Tensor Power of a Cycle

Section 4 of Caballero–Villamizar (`arXiv:2605.27214`), under standard Lean axioms.

## Main declarations

`initialCycleCount`, `initialCycleCount_def`,
`cycleCount_permSymTensorPower_eq_initialCycleCount_of_isCycle`, `initialCycleCount_one_one`,
`initialCycleCount_one_of_gt_one`, `initialCycleCount_k_one`,
`sum_divisors_mul_cycleCount_eq_fixCount_pow`, `initialCycleCount_diag_eq_zero_of_not_dvd`,
`sum_divisors_mul_initialCycleCount_diag`, `sum_divisors_mul_initialCycleCount_diag_of_dvd`,
`initialCycleCount_diag_moebius_of_dvd`, `initialCycleCount_diag_eq_div_sum_divisors`,
`initialCycleCount_diag`, `initialCycleCount_add_rec`, `initialCycleCount_rec`,
`table_initialCycleCount_six_six`, `initialCycleCount_eq_sum_diag_choose`,
`initialCycleCount_eq_exactForm`, `initialCycleCount_eq_exactForm_ringChoose`,
`fixCount_permSymTensorPower_initialCycle`, `cycleCountGenSeries`, `cycleCountGenSeries_def`,
`coeff_cycleCountGenSeries`, `cycleCountBoundaryK`, `cycleCountBoundaryK_def`,
`coeff_cycleCountBoundaryK`, `cycleCountBoundaryN`, `cycleCountBoundaryN_def`,
`coeff_cycleCountBoundaryN`, `cycleCountBoundaryK_eq_closedForm_simple`,
`cycleCountBoundaryK_eq_closedForm`, `cycleCountBoundaryN_eq_closedForm`,
`cycleCountGenSeries_eq_closedForm` (in `Papers.arxiv_2605_27214`).

## Source correspondence & errata

- §4 (`main.tex`, ll. 361–487): `initialCycleCount` through `cycleCountGenSeries_eq_closedForm`,
  covering Thm. `\label{theo:recur}`, Table `\label{tab:C2}`, and Cor. `\label{eq:genFunc}` /
  `\label{eq:ExactForm}`.
- Errata: Eqs. `\label{eq:divBin}`/`\label{eq:inverse}` need `gcd` or $s \mid \ell$ (`_diag*`);
  Cor. `\label{eq:genFunc}` uses $y^{\ell/e}, y^{r(\ell/e)}$ in $\mathcal{A}_{s,\ell}$ and
  $[s=\ell]x^\ell y(1-x)^{-1}$ in $\mathcal{B}_{s,\ell}$ (see `Errata.lean`).
-/

public section
namespace Papers.arxiv_2605_27214
open ArithmeticFunction MvPowerSeries

/-- Number $C^{(\ell,s)}_{n,k}$ of $s$-cycles in `(initialCycle n ℓ hℓ)`$^{\odot k}$. -/
def initialCycleCount (ℓ s n k : ℕ) (hℓ : ℓ ≤ n) : ℕ :=
  cycleCount (permSymTensorPower (initialCycle n ℓ hℓ) k) s
/-- Unfolding of `initialCycleCount` via `cycleCount` and `permSymTensorPower`. -/
theorem initialCycleCount_def (ℓ s n k : ℕ) (hℓ : ℓ ≤ n) : initialCycleCount ℓ s n k hℓ =
    cycleCount (permSymTensorPower (initialCycle n ℓ hℓ) k) s := by rfl
/-- Conjugation reduction $C_s(\sigma^{\odot k}) = C^{(\ell,s)}_{n,k}$ for any $\ell$-cycle. -/
theorem cycleCount_permSymTensorPower_eq_initialCycleCount_of_isCycle {n ℓ : ℕ} (hℓ : ℓ ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ.IsCycle) (hcard : σ.support.card = ℓ) (k s : ℕ) :
    cycleCount (permSymTensorPower σ k) s = initialCycleCount ℓ s n k hℓ :=
  cycleCount_permSymTensorPower_eq_initialCycle_of_isCycle hℓ hσ hcard k s
private theorem initialCycle_one {n : ℕ} (hn : 1 ≤ n) : initialCycle n 1 hn = 1 := by
  ext i; by_cases hi : i.val < 1
  · rw [initialCycle_apply_lt hn hi, Equiv.Perm.one_apply, show finRotate 1 ⟨i.val, hi⟩ =
      ⟨0, Nat.zero_lt_one⟩ from Subsingleton.elim _ _]; exact (Fin.val_castLE hn _).trans (by omega)
  · rw [initialCycle_apply_ge hn (Nat.not_lt.mp hi), Equiv.Perm.one_apply]
/-- For $\ell = 1$ and $s = 1$, $C^{(1,1)}_{n,k} = \binom{n + k - 1}{k}$. -/
theorem initialCycleCount_one_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    initialCycleCount 1 1 n k hn = (n + k - 1).choose k := by
  rw [initialCycleCount_def, initialCycle_one hn, permSymTensorPower_one,
    cycleCount_one_eq_fixCount, fixCount_one, card_sym_fin_eq_choose]
/-- For $\ell = 1$ and $1 < s$, $C^{(1,s)}_{n,k} = 0$. -/
theorem initialCycleCount_one_of_gt_one {n s : ℕ} (hn : 1 ≤ n) (hs : 1 < s) (k : ℕ) :
    initialCycleCount 1 s n k hn = 0 := by
  rw [initialCycleCount_def, initialCycle_one hn, permSymTensorPower_one, cycleCount_def,
    Equiv.Perm.fullCycleType_one, Multiset.count_replicate, ite_eq_right (by omega)]
/-- For $k = 1$ and $1 < \ell \le n$, $C^{(\ell,s)}_{n,1} = [s = \ell] + [s = 1](n - \ell)$. -/
theorem initialCycleCount_k_one {ℓ n : ℕ} (hℓ : ℓ ≤ n) (hℓ1 : 1 < ℓ) (s : ℕ) :
    initialCycleCount ℓ s n 1 hℓ = if s = ℓ then 1 else if s = 1 then n - ℓ else 0 := by
  rw [initialCycleCount_def, cycleCount_permSymTensorPower_one, cycleCount_initialCycle hℓ hℓ1]
private theorem mv_piAntidiag_symm {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (f : ↥(Finset.piAntidiag (Finset.univ : Finset α) k)) (a : α) :
    multiplicityVec ((piAntidiagEquiv (α := α) k).symm f) a = f.1 a :=
  congrFun (by rw [← coe_piAntidiagEquiv_apply, Equiv.apply_symm_apply]) a
private theorem val_subtypePerm_pow {α : Type*} (τ : Equiv.Perm α) {p : α → Prop}
    (hp : ∀ x, p (τ x) ↔ p x) (m : ℕ) (y : {x : α // p x}) :
    ((τ.subtypePerm hp ^ m) y).val = (τ ^ m) y.val := by
  induction m generalizing y with | zero => rfl | succ m ih => rw [pow_succ', pow_succ',
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.subtypePerm_apply, Subtype.coe_mk, ih]
/-- Divisor-sum fixed-point identity $\sum_{e \mid s} e \cdot C_e(\tau) = \mathrm{Fix}(\tau^s)$. -/
theorem sum_divisors_mul_cycleCount_eq_fixCount_pow {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) {s : ℕ} (hs : 1 ≤ s) :
    ∑ e ∈ s.divisors, e * cycleCount τ e = fixCount (τ ^ s) := by
  classical
  let p : α → Prop := fun x ↦ (τ ^ s) x = x; have hp : ∀ x : α, p (τ x) ↔ p x := fun x ↦ by
    dsimp [p]; rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply,
      τ.injective.eq_iff]
  let τ₁ := τ.subtypePerm hp; let τ₂ := τ.subtypePerm (p := fun x ↦ ¬ p x) fun x ↦ not_congr (hp x)
  have hdvd₁ : ∀ e ∈ τ₁.fullCycleType, e ∈ s.divisors := fun e he ↦ Nat.mem_divisors.mpr
    ⟨dvd_trans (Equiv.Perm.dvd_of_mem_parts_partition (σ := τ₁)
      (by rwa [← Equiv.Perm.fullCycleType_def])) (orderOf_dvd_iff_pow_eq_one.mpr <| by
        ext ⟨x, hx⟩; exact (val_subtypePerm_pow τ hp s ⟨x, hx⟩).trans hx), by omega⟩
  have hnot₂ : ∀ e ∈ s.divisors, τ₂.fullCycleType.count e = 0 := fun e he ↦ by
    rw [Multiset.count_eq_zero, Equiv.Perm.fullCycleType_eq_map_univ τ₂ (Equiv.refl _) (f :=
      Quotient.lift (Function.minimalPeriod ⇑τ₂) fun _ _ h ↦ h.minimalPeriod_eq) fun _ ↦ rfl,
      Multiset.mem_map]; rintro ⟨q, _, hqe⟩; refine Quotient.inductionOn q (fun y hqe ↦ ?_) hqe
    obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors he
    exact y.2 ((val_subtypePerm_pow τ _ s y).symm.trans <| congrArg Subtype.val <| by
      change (τ₂ ^ s) y = y; rw [hc, mul_comm e c, pow_mul, Equiv.Perm.coe_pow]
      exact Function.IsPeriodicPt.iterate
        (by rw [← (show Function.minimalPeriod ⇑τ₂ y = e from hqe)]
            exact Function.iterate_minimalPeriod) c)
  calc ∑ e ∈ s.divisors, e * cycleCount τ e
      = ∑ e ∈ s.divisors, τ₁.fullCycleType.count e • e := Finset.sum_congr rfl fun e he ↦ by
        rw [cycleCount_def, Equiv.Perm.fullCycleType_eq_add_subtypePerm τ p hp, Multiset.count_add,
          hnot₂ e he, add_zero, smul_eq_mul, mul_comm]
    _ = ∑ e ∈ τ₁.fullCycleType.toFinset, τ₁.fullCycleType.count e • e := (Finset.sum_subset
        (fun e he ↦ hdvd₁ e (Multiset.mem_toFinset.mp he)) fun e _ he ↦ by
          rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp he), zero_smul]).symm
    _ = fixCount (τ ^ s) := by rw [← Finset.sum_multiset_count, Equiv.Perm.sum_fullCycleType,
        fixCount_def, Fintype.card_subtype]
/-- When $s \nmid \ell$, $C^{(\ell,s)}_{\ell,k} = 0$ for all $1 \le \ell$ and $1 \le k$. -/
theorem initialCycleCount_diag_eq_zero_of_not_dvd {ℓ s k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (hs : ¬ s ∣ ℓ) : initialCycleCount ℓ s ℓ k le_rfl = 0 := by
  rw [initialCycleCount_def, cycleCount_def, Multiset.count_eq_zero]; intro hmem
  rw [Equiv.Perm.fullCycleType_def] at hmem; have hdvd := Equiv.Perm.dvd_of_mem_parts_partition hmem
  have hord : orderOf (initialCycle ℓ ℓ le_rfl) = ℓ := by
    by_cases hℓ1 : 1 < ℓ
    · rw [(isCycle_initialCycle le_rfl hℓ1).orderOf, card_support_initialCycle le_rfl hℓ1]
    · obtain rfl : ℓ = 1 := (by omega); rw [initialCycle_one le_rfl, orderOf_one]
  rw [orderOf_permSymTensorPower _ hk, hord] at hdvd; exact hs hdvd
private theorem initialCycleCount_diag_of_not_dvd {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hs : ¬ s ∣ ℓ) :
    ∀ k : ℕ, initialCycleCount ℓ s ℓ k le_rfl = 0
  | 0 => by rw [initialCycleCount_def, cycleCount_def, show permSymTensorPower
      (initialCycle ℓ ℓ le_rfl) 0 = 1 from Subsingleton.elim _ _, Equiv.Perm.fullCycleType_one,
      Multiset.count_replicate, ite_eq_right (fun h : 1 = s ↦ hs (h ▸ one_dvd ℓ))]
  | k' + 1 => initialCycleCount_diag_eq_zero_of_not_dvd hℓ (Nat.succ_pos k') hs
private theorem val_initialCycle_diag_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : ℕ) (i : Fin ℓ) :
    ((initialCycle ℓ ℓ le_rfl ^ m) i).val = (i.val + m) % ℓ := by
  induction m generalizing i with | zero => simp [Nat.mod_eq_of_lt i.isLt] | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_initialCycle_apply_lt le_rfl
      ((initialCycle ℓ ℓ le_rfl ^ m) i).isLt, ih]
    have := Nat.div_add_mod (i.val + m) ℓ; have := Nat.mod_lt (i.val + m) hℓ; split_ifs with h
    · exact (Nat.dvd_iff_mod_eq_zero.mp ⟨(i.val + m) / ℓ + 1, by linarith⟩).symm
    · rw [show i.val + (m + 1) = ((i.val + m) % ℓ + 1) + ((i.val + m) / ℓ) * ℓ by linarith,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_le_of_ne (Nat.succ_le_of_lt ‹_›) h)]
private theorem inv_pow_initialCycle_eq_iff_mod_gcd {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (v : Fin ℓ → ℕ) :
    (∀ i : Fin ℓ, v ((initialCycle ℓ ℓ le_rfl ^ s) i) = v i) ↔ ∀ i : Fin ℓ, v i = v ⟨i.val %
      Nat.gcd ℓ s, lt_of_lt_of_le (Nat.mod_lt _ (Nat.gcd_pos_of_pos_left s hℓ))
      (Nat.gcd_le_left s hℓ)⟩ := by
  let g := Nat.gcd ℓ s; have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s hℓ
  have hg_le : g ≤ ℓ := Nat.gcd_le_left s hℓ; let ρ := initialCycle ℓ ℓ le_rfl ^ s; constructor
  · intro hv i; have hpow : ∀ t j, v ((ρ ^ t) j) = v j := fun t ↦ by induction t with
      | zero => simp | succ t ih => intro j; rw [pow_succ', Equiv.Perm.mul_apply, hv, ih]
    let r₀ : Fin ℓ := ⟨i.val % g, lt_of_lt_of_le (Nat.mod_lt _ hg_pos) hg_le⟩
    let q := i.val / g; let u : ℕ := (Nat.gcdB ℓ s * (q : ℤ) % (ℓ : ℤ)).toNat
    have hr₀ : (ρ ^ u) r₀ = i := Fin.ext <| by
      rw [show ρ ^ u = initialCycle ℓ ℓ le_rfl ^ (s * u) from (pow_mul _ s u).symm,
        val_initialCycle_diag_pow hℓ]; dsimp [r₀]; zify
      rw [Int.add_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.mul_emod,
        Int.emod_emod_of_dvd _ dvd_rfl, ← Int.mul_emod, ← Int.add_emod, show (i.val : ℤ) % g +
          (s : ℤ) * (Nat.gcdB ℓ s * q) = (i.val : ℤ) + (ℓ : ℤ) * (-Nat.gcdA ℓ s * q) by
          have := congrArg (· * (q : ℤ)) (Nat.gcd_eq_gcd_ab ℓ s)
          have : (i.val : ℤ) % g + (g : ℤ) * q = i.val := mod_cast Nat.mod_add_div _ _; linarith,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)]
    exact (congrArg v hr₀).symm.trans (hpow u r₀)
  · intro hv i; rw [hv (ρ i), hv i]; congr 1; apply Fin.ext; dsimp
    rw [val_initialCycle_diag_pow hℓ s i, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ℓ s),
      Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (Nat.gcd_dvd_right ℓ s), add_zero, Nat.mod_mod]
/-- General diagonal divisor-sum identity for $1 \le \ell$, $1 \le s$, and any $k$. -/
theorem sum_divisors_mul_initialCycleCount_diag {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hs : 1 ≤ s) (k : ℕ) :
    ∑ e ∈ s.divisors, e * initialCycleCount ℓ e ℓ k le_rfl = if (ℓ / Nat.gcd ℓ s) ∣ k then
      (Nat.gcd ℓ s + k / (ℓ / Nat.gcd ℓ s) - 1).choose (Nat.gcd ℓ s - 1) else 0 := by
  simp_rw [initialCycleCount_def, sum_divisors_mul_cycleCount_eq_fixCount_pow _ hs,
    ← permSymTensorPower_pow]
  let σs := initialCycle ℓ ℓ le_rfl ^ s; let g := Nat.gcd ℓ s; let q := ℓ / g
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left s hℓ; have hg_le : g ≤ ℓ := Nat.gcd_le_left s hℓ
  have hq_mul : q * g = ℓ := Nat.div_mul_cancel (Nat.gcd_dvd_left ℓ s)
  have hq_pos : 1 ≤ q := Nat.pos_of_mul_pos_right (by rw [hq_mul]; omega)
  let castG : Fin g → Fin ℓ := fun b ↦ ⟨b.val, lt_of_lt_of_le b.isLt hg_le⟩
  have hfix : ∀ x : Sym (Fin ℓ) k, permSymTensorPower σs k x = x ↔ ∀ i : Fin ℓ,
      multiplicityVec x i = multiplicityVec x (castG ⟨i.val % g, Nat.mod_lt _ hg_pos⟩) := fun x ↦ by
    rw [permSymTensorPower_apply, ext_multiplicityVec]
    refine ⟨fun h ↦ (inv_pow_initialCycle_eq_iff_mod_gcd hℓ _).mp fun i ↦ by
        have := h (σs i); rwa [multiplicityVec_map_perm, eq_comm] at this, fun h a ↦ ?_⟩
    conv_lhs => rw [← σs.apply_symm_apply a, multiplicityVec_map_perm]
    exact ((inv_pow_initialCycle_eq_iff_mod_gcd hℓ _).mpr h (σs.symm a)).symm.trans
      (by rw [σs.apply_symm_apply])
  have hsum : ∀ u : Fin g → ℕ, (∑ i : Fin ℓ, u ⟨i.val % g, Nat.mod_lt _ hg_pos⟩) =
      q * ∑ b : Fin g, u b := fun u ↦ by
    rw [← (finProdFinEquiv.trans (finCongr hq_mul)).sum_comp, Fintype.sum_prod_type]
    simp_rw [show ∀ (a : Fin q) (b : Fin g), (⟨((finProdFinEquiv.trans (finCongr hq_mul))
        (a, b)).val % g, Nat.mod_lt _ hg_pos⟩ : Fin g) = b from fun a b ↦ Fin.ext <| by
      change (b.val + g * a.val) % g = b.val; rw [Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt b.isLt], Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [fixCount_def, ← Fintype.card_subtype]; by_cases hqk : q ∣ k
  · rw [ite_eq_left hqk]; let m := k / q; have hqm : q * m = k := Nat.mul_div_cancel' hqk
    let eG : {x : Sym (Fin ℓ) k // permSymTensorPower σs k x = x} ≃ Sym (Fin g) m :=
      { toFun := fun ⟨x, hx⟩ ↦ (piAntidiagEquiv m).symm ⟨fun b ↦ multiplicityVec x (castG b),
          Finset.mem_piAntidiag.mpr ⟨Nat.eq_of_mul_eq_mul_left hq_pos <| by
            rw [← hsum (fun b ↦ multiplicityVec x (castG b)),
              ← Finset.sum_congr rfl fun i _ ↦ (hfix x).mp hx i, sum_multiplicityVec, hqm],
            fun _ _ ↦ Finset.mem_univ _⟩⟩
        invFun := fun y ↦ ⟨(piAntidiagEquiv k).symm ⟨fun i ↦ multiplicityVec y ⟨i.val % g,
          Nat.mod_lt _ hg_pos⟩, Finset.mem_piAntidiag.mpr ⟨by rw [hsum, sum_multiplicityVec, hqm],
            fun _ _ ↦ Finset.mem_univ _⟩⟩, (hfix _).mpr fun i ↦ by
          simp only [mv_piAntidiag_symm]; exact congrArg (multiplicityVec y) <|
            Fin.ext (Nat.mod_eq_of_lt (Nat.mod_lt _ hg_pos)).symm⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| ext_multiplicityVec.mpr fun i ↦ by
          simp only [mv_piAntidiag_symm]; exact ((hfix x).mp hx i).symm
        right_inv := fun y ↦ ext_multiplicityVec.mpr fun b ↦ by
          simp only [mv_piAntidiag_symm]; exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt b.isLt)) }
    rw [Fintype.card_congr eG, card_sym_fin_eq_choose_pred hg_pos, add_comm m g]
  · rw [ite_eq_right hqk, Fintype.card_eq_zero_iff]; exact ⟨fun ⟨x, hx⟩ ↦ hqk ⟨∑ b : Fin g,
      multiplicityVec x (castG b), (sum_multiplicityVec x).symm.trans ((Finset.sum_congr rfl
        fun i _ ↦ (hfix x).mp hx i).trans (hsum fun b ↦ multiplicityVec x (castG b)))⟩⟩
/-- Specialization of `sum_divisors_mul_initialCycleCount_diag` when $s \mid \ell$. -/
theorem sum_divisors_mul_initialCycleCount_diag_of_dvd {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hs : 1 ≤ s)
    (hdvd : s ∣ ℓ) (k : ℕ) : ∑ e ∈ s.divisors, e * initialCycleCount ℓ e ℓ k le_rfl =
      if (ℓ / s) ∣ k then (s + k / (ℓ / s) - 1).choose (s - 1) else 0 := by
  rw [sum_divisors_mul_initialCycleCount_diag hℓ hs k, Nat.gcd_eq_right hdvd]
/-- Möbius-inverted diagonal identity for $s \mid \ell$. -/
theorem initialCycleCount_diag_moebius_of_dvd {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hdvd : s ∣ ℓ) (k : ℕ) :
    (s : ℚ) * (initialCycleCount ℓ s ℓ k le_rfl : ℚ) = ∑ e ∈ s.divisors, (moebius e : ℚ) *
      if (s / e) ∣ ℓ ∧ (ℓ / (s / e)) ∣ k then
        ((s / e + k / (ℓ / (s / e)) - 1).choose (s / e - 1) : ℚ) else 0 := by
  have hmoeb := (sum_eq_iff_sum_mul_moebius_eq_on {d : ℕ | d ∣ ℓ} (fun _ _ ↦ dvd_trans)
    (f := fun e ↦ (e : ℚ) * (initialCycleCount ℓ e ℓ k le_rfl : ℚ))
    (g := fun d ↦ if d ∣ ℓ ∧ (ℓ / d) ∣ k then ((d + k / (ℓ / d) - 1).choose (d - 1) : ℚ) else 0)).mp
    (fun d hd hd_dvd ↦ by
      have hnat := congrArg (Nat.cast (R := ℚ))
        (sum_divisors_mul_initialCycleCount_diag_of_dvd hℓ hd hd_dvd k)
      push_cast at hnat; simpa only [show d ∣ ℓ from hd_dvd, true_and] using hnat)
    s (Nat.pos_of_dvd_of_pos hdvd hℓ) hdvd
  rw [← hmoeb, ← Nat.map_div_right_divisors, Finset.sum_map]; rfl
/-- Divisor-sum formula for $C^{(\ell,s)}_{\ell,k}$ over $\mathbb{Q}$ in terms of $\mu(s / e)$. -/
theorem initialCycleCount_diag_eq_div_sum_divisors {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hs : 1 ≤ s) (k : ℕ) :
    (initialCycleCount ℓ s ℓ k le_rfl : ℚ) = (if s ∣ ℓ then (1 : ℚ) / s else 0) * ∑ e ∈ s.divisors,
      (moebius (s / e) : ℚ) *
        if (ℓ / e) ∣ k then ((e + k / (ℓ / e) - 1).choose (e - 1) : ℚ) else 0 := by
  by_cases hdvd : s ∣ ℓ
  · rw [ite_eq_left hdvd]; have hs_ne : (s : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hs_ne; rw [initialCycleCount_diag_moebius_of_dvd hℓ hdvd k, ← mul_assoc,
      mul_one_div_cancel hs_ne, one_mul]
    let H : ℕ × ℕ → ℚ := fun p ↦ (moebius p.1 : ℚ) *
      if p.2 ∣ ℓ ∧ (ℓ / p.2) ∣ k then ((p.2 + k / (ℓ / p.2) - 1).choose (p.2 - 1) : ℚ) else 0
    have hswap : (∑ e ∈ s.divisors, H (e, s / e)) = ∑ e ∈ s.divisors, H (s / e, e) :=
      (by rw [← Nat.map_div_right_divisors, Finset.sum_map]; rfl :
        _ = ∑ p ∈ s.divisorsAntidiagonal, H p).trans
        (by rw [← Nat.map_div_left_divisors, Finset.sum_map]; rfl)
    exact hswap.trans (Finset.sum_congr rfl fun e he ↦ by
      dsimp [H]; simp only [dvd_trans (Nat.dvd_of_mem_divisors he) hdvd, true_and])
  · rw [ite_eq_right hdvd, zero_mul, initialCycleCount_diag_of_not_dvd hℓ hdvd k, Nat.cast_zero]
/-- Closed-form Möbius formula for the diagonal boundary $C^{(\ell,s)}_{\ell,k}$ in $\mathbb{Q}$. -/
theorem initialCycleCount_diag {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hs : 1 ≤ s) (k : ℕ) :
    (initialCycleCount ℓ s ℓ k le_rfl : ℚ) = (if s ∣ ℓ ∧ (ℓ / s) ∣ k then 1 else 0) *
      ((ℓ : ℚ) / (s * ℓ + s * k : ℚ)) * ∑ e ∈ (Nat.gcd s (s * k / ℓ)).divisors,
        (moebius e : ℚ) * (((s + s * k / ℓ) / e).choose (s / e) : ℚ) := by
  have hs0 : s ≠ 0 := by omega
  by_cases hcond : s ∣ ℓ ∧ (ℓ / s) ∣ k
  · rcases hcond with ⟨hsℓ, hd_k⟩; rw [ite_eq_left ⟨hsℓ, hd_k⟩, one_mul]
    let d := ℓ / s; let m := k / d; have hsd : s * d = ℓ := Nat.mul_div_cancel' hsℓ
    have hd_pos : 1 ≤ d := Nat.pos_of_mul_pos_left (by rw [hsd]; omega)
    have hdm : d * m = k := Nat.mul_div_cancel' hd_k; have hsk : s * k = ℓ * m := by
      rw [← hdm, ← mul_assoc, hsd]
    rw [show s * k / ℓ = m by rw [hsk, Nat.mul_div_right m hℓ]]
    apply mul_left_cancel₀ (by positivity : (s : ℚ) ≠ 0)
    rw [initialCycleCount_diag_moebius_of_dvd hℓ hsℓ k, ← mul_assoc]
    have hdiv_se : ∀ {e : ℕ}, e ∣ s → ℓ / (s / e) = e * d := fun {e} he_s ↦ by
      have hes : (s / e) * (e * d) = ℓ := by rw [← mul_assoc, Nat.div_mul_cancel he_s, hsd]
      rw [← hes, Nat.mul_div_right _ (Nat.pos_of_mul_pos_right (by rw [hes]; omega))]
    rw [← Finset.sum_subset (Nat.divisors_subset_of_dvd hs0 (Nat.gcd_dvd_left s m)) fun e he hn ↦
      by rw [ite_eq_right (fun ⟨_, h2⟩ ↦ hn <| by
          rw [hdiv_se (Nat.dvd_of_mem_divisors he), mul_comm e d, ← hdm] at h2
          exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors he)
            ((mul_dvd_mul_iff_left (by omega : d ≠ 0)).mp h2), Nat.gcd_ne_zero_left hs0⟩),
          mul_zero], Finset.mul_sum]; refine Finset.sum_congr rfl fun e he ↦ ?_
    have he_gcd := Nat.dvd_of_mem_divisors he; have he_pos := Nat.pos_of_mem_divisors he
    let s' := s / e; let m' := m / e
    have hes' := Nat.mul_div_cancel' (dvd_trans he_gcd (Nat.gcd_dvd_left s m))
    have hem' := Nat.mul_div_cancel' (dvd_trans he_gcd (Nat.gcd_dvd_right s m))
    have hs'_pos : 1 ≤ s' := Nat.pos_of_mul_pos_left (by rw [hes']; omega)
    rw [ite_eq_left ⟨dvd_trans ⟨e, by rw [mul_comm, hes']⟩ hsℓ, by
        rw [hdiv_se (dvd_trans he_gcd (Nat.gcd_dvd_left s m)), ← hdm, ← hem']; exact ⟨m', by ring⟩⟩,
      show k / (ℓ / s') = m' by rw [hdiv_se (dvd_trans he_gcd (Nat.gcd_dvd_left s m)), ← hdm,
        ← hem', show d * (e * m') = (e * d) * m' by ring, Nat.mul_div_right m' (by positivity)],
      show (s + m) / e = s' + m' by rw [← hes', ← hem', ← mul_add, Nat.mul_div_right _ he_pos]]
    have hnat : (s' + m' - 1).choose (s' - 1) * (s * ℓ + s * k) = s * (s' + m').choose s' * ℓ := by
      have habs := Nat.add_one_mul_choose_eq (s' + m' - 1) (s' - 1)
      rw [Nat.sub_add_cancel (Nat.le_add_right_of_le hs'_pos), Nat.sub_add_cancel hs'_pos] at habs
      calc _ = ℓ * e * ((s' + m') * (s' + m' - 1).choose (s' - 1)) := by
            rw [hsk, ← hes', ← hem']; ring
        _ = _ := by rw [habs, ← hes']; ring
    rw [show (s : ℚ) * ((ℓ : ℚ) / (s * ℓ + s * k)) * ((moebius e : ℚ) * ((s' + m').choose s' : ℚ)) =
      (moebius e : ℚ) * ((s : ℚ) * ((s' + m').choose s' : ℚ) * ℓ / (s * ℓ + s * k)) by ring]
    congr 1; rw [eq_comm, div_eq_iff (by positivity : (s : ℚ) * ℓ + s * k ≠ 0)]
    exact_mod_cast hnat.symm
  · rw [ite_eq_right hcond, zero_mul, zero_mul]; by_cases hsℓ : s ∣ ℓ
    · have h0 := sum_divisors_mul_initialCycleCount_diag_of_dvd hℓ hs hsℓ k
      rw [ite_eq_right (fun hk_d ↦ hcond ⟨hsℓ, hk_d⟩), Finset.sum_eq_zero_iff] at h0
      exact_mod_cast (mul_eq_zero.mp (h0 s (Nat.mem_divisors_self s hs0))).resolve_left hs0
    · rw [initialCycleCount_diag_of_not_dvd hℓ hsℓ k, Nat.cast_zero]
private theorem initialCycle_castLE {ℓ n : ℕ} (hℓn : ℓ < n) (j : Fin (n - 1)) :
    initialCycle n ℓ hℓn.le (Fin.castLE (by omega) j) =
      Fin.castLE (by omega) (initialCycle (n - 1) ℓ (by omega) j) := by
  by_cases hj : j.val < ℓ
  · rw [initialCycle_apply_lt hℓn.le (show j.val < ℓ from hj), initialCycle_apply_lt (by omega) hj]
    rfl
  · rw [initialCycle_apply_ge hℓn.le (Nat.not_lt.mp hj), initialCycle_apply_ge (by omega)
      (Nat.not_lt.mp hj)]
/-- Pascal-type recursion $C^{(\ell,s)}_{n,k} = C^{(\ell,s)}_{n-1,k} + C^{(\ell,s)}_{n,k-1}$. -/
theorem initialCycleCount_add_rec {ℓ s n k : ℕ} (hℓ : ℓ ≤ n) (hℓn : ℓ < n) (hk : 1 ≤ k) :
    initialCycleCount ℓ s n k hℓ =
      initialCycleCount ℓ s (n - 1) k (by omega) + initialCycleCount ℓ s n (k - 1) hℓ := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  simp only [Nat.add_sub_cancel]; let σ := initialCycle n ℓ hℓ
  let last : Fin n := ⟨n - 1, by omega⟩; let σ' := initialCycle (n - 1) ℓ (by omega)
  let τ := permSymTensorPower σ (k' + 1)
  have hσ_last : σ last = last := initialCycle_apply_ge hℓ (show ℓ ≤ n - 1 by omega)
  have hσ_iff : ∀ a, σ a = last ↔ a = last :=
    fun a ↦ ⟨fun h ↦ σ.injective (h.trans hσ_last.symm), fun h ↦ h ▸ hσ_last⟩
  let p : Sym (Fin n) (k' + 1) → Prop := fun x ↦ last ∉ x; have hp : ∀ x, p (τ x) ↔ p x :=
    fun x ↦ by dsimp [p, τ]; rw [permSymTensorPower_apply, Sym.mem_map]; simp only [hσ_iff,
      exists_eq_right]
  let emb : Fin (n - 1) → Fin n := Fin.castLE (Nat.sub_le n 1)
  have hrange : ∀ x, x ∈ Set.range (Sym.map emb : Sym (Fin (n - 1)) (k' + 1) → _) ↔ p x := by
    intro x; rw [Sym.mem_range_map]; refine ⟨fun hm hx ↦ ?_, fun hx a ha ↦ ⟨⟨a.val,
      lt_of_le_of_ne (Nat.le_sub_one_of_lt a.isLt) fun h ↦ hx ((Fin.ext h : a = last) ▸ ha)⟩, rfl⟩⟩
    obtain ⟨j, hj⟩ := hm last hx; exact j.isLt.ne (congrArg Fin.val hj)
  let e₀ := (Equiv.ofInjective (Sym.map emb : Sym (Fin (n - 1)) (k' + 1) → _) fun _ _ h ↦
    Sym.ext (Multiset.map_injective (Fin.castLE_injective _) (congrArg Sym.toMultiset h))).trans
    (Equiv.subtypeEquivRight hrange)
  let e₁ := (Equiv.ofInjective (Sym.cons last : Sym (Fin n) k' → _) fun _ _ h ↦
    (Sym.cons_inj_right last _ _).mp h).trans (Equiv.subtypeEquivRight (q := fun x ↦ ¬ p x)
    fun x ↦ by rw [Sym.range_cons, Sym.mem_basepointDivisor]; exact not_not.symm)
  have he₀ : e₀.permCongr (permSymTensorPower σ' (k' + 1)) = τ.subtypePerm hp :=
    Equiv.Perm.ext fun q ↦ Subtype.ext <| by
      obtain ⟨z, rfl⟩ := e₀.surjective q; rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      change Sym.map emb (permSymTensorPower σ' (k' + 1) z) =
        permSymTensorPower σ (k' + 1) (Sym.map emb z)
      rw [permSymTensorPower_apply, permSymTensorPower_apply, Sym.map_map, Sym.map_map]
      exact congrArg (Sym.map · z) (funext fun j ↦ (initialCycle_castLE hℓn j).symm)
  have he₁ : e₁.permCongr (permSymTensorPower σ k') =
      τ.subtypePerm (p := fun x ↦ ¬ p x) (fun x ↦ not_congr (hp x)) :=
    Equiv.Perm.ext fun q ↦ Subtype.ext <| by
      obtain ⟨y, rfl⟩ := e₁.surjective q; rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      change last ::ₛ permSymTensorPower σ k' y = permSymTensorPower σ (k' + 1) (last ::ₛ y)
      rw [permSymTensorPower_apply, permSymTensorPower_apply, Sym.map_cons, hσ_last]
  simp only [initialCycleCount_def, cycleCount_def]; change τ.fullCycleType.count s = _
  rw [Equiv.Perm.fullCycleType_eq_add_subtypePerm τ p hp, Multiset.count_add, ← he₀, ← he₁,
    Equiv.Perm.fullCycleType_permCongr, Equiv.Perm.fullCycleType_permCongr]
/-- Complete five-branch piecewise recursion for $C^{(\ell,s)}_{n,k}$ over $\mathbb{Q}$. -/
theorem initialCycleCount_rec {ℓ s n k : ℕ} (hℓ1 : 1 < ℓ) (hs1 : 1 ≤ s) (hℓ : ℓ ≤ n)
    (hk : 1 ≤ k) : (initialCycleCount ℓ s n k hℓ : ℚ) =
      if k = 1 ∧ s = ℓ then 1 else if k = 1 ∧ s = 1 then (n - ℓ : ℚ) else if k = 1 then 0
      else if hnℓ : n = ℓ then (if s ∣ ℓ ∧ (ℓ / s) ∣ k then 1 else 0) *
        ((ℓ : ℚ) / (s * ℓ + s * k : ℚ)) * ∑ e ∈ (Nat.gcd s (s * k / ℓ)).divisors,
          (moebius e : ℚ) * (((s + s * k / ℓ) / e).choose (s / e) : ℚ)
      else (initialCycleCount ℓ s (n - 1) k (by omega) : ℚ) +
        (initialCycleCount ℓ s n (k - 1) hℓ : ℚ) := by
  by_cases hk1 : k = 1
  · subst hk1; rw [initialCycleCount_k_one hℓ hℓ1 s]; by_cases hsℓ : s = ℓ
    · subst hsℓ; simp
    · by_cases hs1' : s = 1 <;> [simp [hs1', Nat.cast_sub hℓ]; simp [hsℓ, hs1']]
  · simp only [hk1, false_and, ↓reduceIte]; by_cases hnℓ : n = ℓ
    · subst hnℓ; rw [dite_eq_left rfl]; exact initialCycleCount_diag (by omega) hs1 k
    · rw [dite_eq_right hnℓ, initialCycleCount_add_rec hℓ (by omega) hk, Nat.cast_add]
private theorem row_six_six_step {n : ℕ} (hn : 6 ≤ n) {v w : Fin 9 → ℕ}
    (hv : ∀ j : Fin 9, initialCycleCount 6 6 n (1 + j.val) hn = v j) (hw0 : w 0 = 1)
    (hws : ∀ j : Fin 8, w j.succ = v j.succ + w j.castSucc) :
    ∀ j : Fin 9, initialCycleCount 6 6 (n + 1) (1 + j.val) (by omega) = w j := fun j ↦ by
  induction j using Fin.induction with
  | zero => apply Nat.cast_injective (R := ℚ); rw [show 1 + (0 : Fin 9).val = 1 from rfl,
      initialCycleCount_rec (by decide) (by decide) (by omega) (by decide), hw0]; simp
  | succ j' ih => apply Nat.cast_injective (R := ℚ); rw [initialCycleCount_rec (by decide)
      (by decide) (by omega) (by omega)]; simp only [show 1 + j'.succ.val ≠ 1 by
        simp [Fin.val_succ], false_and, ↓reduceIte, show n + 1 ≠ 6 by omega, ↓reduceDIte,
      Nat.add_sub_cancel]; rw [hv j'.succ, show 1 + j'.succ.val - 1 = 1 + j'.castSucc.val by
      rw [Fin.val_succ, Fin.val_castSucc]; omega, ih, hws j']; push_cast; ring
/-- Verification of all $54$ entries of $C^{(6,6)}_{n,k}$ ($6 \le n \le 11$, $1 \le k \le 9$). -/
theorem table_initialCycleCount_six_six : (fun (i : Fin 6) (j : Fin 9) ↦
    initialCycleCount 6 6 (6 + i.val) (1 + j.val) (Nat.le_add_right 6 i.val)) =
      ![![1, 3, 9, 20, 42, 75, 132, 212, 333], ![1, 4, 13, 33, 75, 150, 282, 494, 827],
        ![1, 5, 18, 51, 126, 276, 558, 1052, 1879], ![1, 6, 24, 75, 201, 477, 1035, 2087, 3966],
        ![1, 7, 31, 106, 307, 784, 1819, 3906, 7872],
        ![1, 8, 39, 145, 452, 1236, 3055, 6961, 14833]] := by
  have hmu6 : moebius 6 = 1 := by rw [show (6 : ℕ) = 2 * 3 from rfl,
    isMultiplicative_moebius.map_mul_of_coprime (by decide), moebius_apply_prime Nat.prime_two,
    moebius_apply_prime Nat.prime_three]; norm_num
  have h0 : ∀ j : Fin 9, initialCycleCount 6 6 6 (1 + j.val) le_rfl = ![1, 3, 9, 20, 42, 75,
      132, 212, 333] j := fun j ↦ by
    apply Nat.cast_injective (R := ℚ); rw [initialCycleCount_rec (by decide) (by decide) le_rfl
      (by omega)]; fin_cases j <;> norm_num [moebius_apply_one, moebius_apply_prime Nat.prime_two,
      moebius_apply_prime Nat.prime_three, hmu6, show Nat.divisors 1 = {1} by decide,
      show Nat.divisors 2 = {1, 2} by decide, show Nat.divisors 3 = {1, 3} by decide,
      show Nat.divisors 6 = {1, 2, 3, 6} by decide, Nat.choose_zero_right, Nat.choose_zero_succ,
      Nat.choose_succ_succ]
  let st := @row_six_six_step
  have h1 := st le_rfl h0 (w := ![1, 4, 13, 33, 75, 150, 282, 494, 827]) rfl (by decide)
  have h2 := st (by decide) h1 (w := ![1, 5, 18, 51, 126, 276, 558, 1052, 1879]) rfl (by decide)
  have h3 := st (by decide) h2 (w := ![1, 6, 24, 75, 201, 477, 1035, 2087, 3966]) rfl (by decide)
  have h4 := st (by decide) h3 (w := ![1, 7, 31, 106, 307, 784, 1819, 3906, 7872]) rfl (by decide)
  have h5 := st (by decide) h4 (w := ![1, 8, 39, 145, 452, 1236, 3055, 6961, 14833]) rfl (by decide)
  ext i j; fin_cases i <;> [exact h0 j; exact h1 j; exact h2 j; exact h3 j; exact h4 j; exact h5 j]
/-- Convolution identity expressing $C^{(\ell,s)}_{n,k}$ in terms of diagonal boundary values. -/
theorem initialCycleCount_eq_sum_diag_choose {ℓ s n k : ℕ} (hℓ1 : 1 < ℓ) (hℓ : ℓ ≤ n)
    (hk : 1 ≤ k) : initialCycleCount ℓ s n k hℓ =
      (∑ r ∈ Finset.Icc 1 k, initialCycleCount ℓ s ℓ r le_rfl *
        (k - r + n - ℓ - 1).choose (k - r)) + if s = 1 then (k + n - ℓ - 1).choose k else 0 := by
  let B : ℕ → ℕ → ℕ := fun m b ↦ (b + m - ℓ - 1).choose b
  let c := fun r ↦ initialCycleCount ℓ s ℓ r le_rfl
  have hB : ∀ {m b : ℕ}, ℓ < m → 1 ≤ b → B (m - 1) b + B m (b - 1) = B m b := fun {m b} hm hb ↦ by
    have hp := Nat.choose_succ_succ' (b + m - ℓ - 2) (b - 1)
    rw [show b + m - ℓ - 2 + 1 = b + m - ℓ - 1 by omega, show b - 1 + 1 = b by omega] at hp
    rw [show B (m - 1) b = (b + m - ℓ - 2).choose b by simp [B, show b + (m - 1) - ℓ - 1 =
      b + m - ℓ - 2 by omega], show B m (b - 1) = (b + m - ℓ - 2).choose (b - 1) by simp [B,
      show b - 1 + m - ℓ - 1 = b + m - ℓ - 2 by omega], show B m b = (b + m - ℓ - 1).choose b from
      rfl]; omega
  suffices h : ∀ d n k : ℕ, (hℓ : ℓ ≤ n) → 1 ≤ k → (n - ℓ) + (k - 1) = d →
      initialCycleCount ℓ s n k hℓ =
        (∑ r ∈ Finset.Icc 1 k, c r * B n (k - r)) + if s = 1 then B n k else 0 from
    h ((n - ℓ) + (k - 1)) n k hℓ hk rfl
  intro d; induction d with
  | zero => intro n k hℓ hk hd; obtain ⟨rfl, rfl⟩ : n = ℓ ∧ k = 1 := (by omega); simp [B, c]
  | succ d ih =>
    intro n k hℓ hk hd; by_cases hnℓ : n = ℓ
    · subst hnℓ; rw [Finset.sum_eq_single k (fun r hr _ ↦ by
        have := (Finset.mem_Icc.mp hr).2
        simp [B, Nat.choose_eq_zero_of_lt (show k - r + n - n - 1 < k - r by omega)]) (fun h ↦
          absurd (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) h)]
      simp [B, c, Nat.choose_eq_zero_of_lt (show k + n - n - 1 < k by omega)]
    · by_cases hk1 : k = 1
      · subst hk1; rw [Finset.Icc_self, Finset.sum_singleton, initialCycleCount_k_one hℓ hℓ1 s]
        dsimp [c]; rw [initialCycleCount_k_one le_rfl hℓ1 s]; simp only [B, Nat.sub_self,
          Nat.choose_zero_right, mul_one, show 1 + n - ℓ - 1 = n - ℓ by omega, Nat.choose_one_right]
        split_ifs <;> omega
      · have hn_gt : ℓ < n := by omega
        rw [initialCycleCount_add_rec hℓ hn_gt hk, ih (n - 1) k (by omega) hk (by omega),
          ih n (k - 1) hℓ (by omega) (by omega), show Finset.Icc 1 k = insert k
            (Finset.Icc 1 (k - 1)) by ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by rw [Finset.mem_Icc]; omega)]
        conv_rhs => rw [Finset.sum_insert (by rw [Finset.mem_Icc]; omega)]
        have hsum : (∑ r ∈ Finset.Icc 1 (k - 1), c r * B (n - 1) (k - r)) +
            (∑ r ∈ Finset.Icc 1 (k - 1), c r * B n (k - 1 - r)) =
            ∑ r ∈ Finset.Icc 1 (k - 1), c r * B n (k - r) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
          have := (Finset.mem_Icc.mp hr).2; rw [← mul_add, show k - 1 - r = k - r - 1 by omega,
            hB hn_gt (by omega)]
        linarith [congrArg (c k * ·) (show B (n - 1) (k - k) = B n (k - k) by simp [B]),
          show (if s = 1 then B (n - 1) k else 0) + (if s = 1 then B n (k - 1) else 0) =
            if s = 1 then B n k else 0 by split_ifs <;> [exact hB hn_gt hk; rfl]]
private theorem sum_moebius_div_eq_ite (s : ℕ) :
    ∑ e ∈ s.divisors, (moebius (s / e) : ℚ) = if s = 1 then 1 else 0 := by
  have hmul := congrArg (fun f : ArithmeticFunction ℚ ↦ f s) coe_moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, ← Nat.map_div_left_divisors,
    Finset.sum_map] at hmul; rw [← hmul]; refine Finset.sum_congr rfl fun e he ↦ ?_
  change (moebius (s / e) : ℚ) = (moebius (s / e) : ℚ) * ((zeta e : ℕ) : ℚ)
  rw [zeta_apply, ite_eq_right (Nat.pos_of_mem_divisors he).ne', Nat.cast_one, mul_one]
/-- Exact closed form for $C^{(\ell,s)}_{n,k}$ in $\mathbb{Q}$ ($1 < \ell \le n$, $1 \le s, k$). -/
theorem initialCycleCount_eq_exactForm {ℓ s n k : ℕ} (hℓ1 : 1 < ℓ) (hs : 1 ≤ s) (hℓ : ℓ ≤ n)
    (hk : 1 ≤ k) : (initialCycleCount ℓ s n k hℓ : ℚ) = (if s ∣ ℓ then (1 : ℚ) / s else 0) *
      ∑ e ∈ s.divisors, (moebius (s / e) : ℚ) * ∑ r ∈ Finset.range (k * e / ℓ + 1),
        ((e + r - 1).choose (e - 1) : ℚ) *
          ((k - r * (ℓ / e) + n - ℓ - 1).choose (k - r * (ℓ / e)) : ℚ) := by
  rw [initialCycleCount_eq_sum_diag_choose hℓ1 hℓ hk, Nat.cast_add, Nat.cast_sum]
  simp_rw [Nat.cast_mul]; by_cases hdvd : s ∣ ℓ
  · rw [ite_eq_left hdvd]; let term := fun e r : ℕ ↦ ((e + r - 1).choose (e - 1) : ℚ) *
      ((k - r * (ℓ / e) + n - ℓ - 1).choose (k - r * (ℓ / e)) : ℚ)
    have hdiag : (∑ r ∈ Finset.Icc 1 k, (initialCycleCount ℓ s ℓ r le_rfl : ℚ) *
          ((k - r + n - ℓ - 1).choose (k - r) : ℚ)) = ((1 : ℚ) / s) *
        ∑ e ∈ s.divisors, (moebius (s / e) : ℚ) * ∑ r ∈ Finset.Icc 1 (k * e / ℓ), term e r := by
      simp_rw [fun r ↦ (initialCycleCount_diag_eq_div_sum_divisors (ℓ := ℓ) (by omega) hs r).trans
        (by rw [ite_eq_left hdvd]), mul_assoc, ← Finset.mul_sum]; congr 1
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e he ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
      have he_dvd := dvd_trans (Nat.dvd_of_mem_divisors he) hdvd; let q := ℓ / e
      have he_pos := Nat.pos_of_mem_divisors he; have hqe : q * e = ℓ := Nat.div_mul_cancel he_dvd
      have hq_pos : 1 ≤ q := Nat.pos_of_mul_pos_right (by rw [hqe]; omega)
      rw [show k * e / ℓ = k / q by rw [← hqe, Nat.mul_div_mul_right k q he_pos]]
      simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
      have him : (Finset.Icc 1 (k / q)).image (· * q) = (Finset.Icc 1 k).filter (q ∣ ·) := by
        ext r; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]; constructor
        · rintro ⟨m, ⟨hm1, hmk⟩, rfl⟩; exact ⟨⟨by nlinarith, (Nat.le_div_iff_mul_le hq_pos).mp hmk⟩,
            m, mul_comm m q⟩
        · rintro ⟨⟨hr1, hrk⟩, m, rfl⟩; exact ⟨m, ⟨Nat.pos_of_mul_pos_left
            (lt_of_lt_of_le Nat.zero_lt_one hr1), (Nat.le_div_iff_mul_le hq_pos).mpr
            (mul_comm q m ▸ hrk)⟩, mul_comm m q⟩
      rw [← him, Finset.sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hq_pos h)]
      exact Finset.sum_congr rfl fun m _ ↦ by dsimp [term, q]; rw [Nat.mul_div_left m hq_pos]
    have hr0 : ((if s = 1 then (k + n - ℓ - 1).choose k else 0 : ℕ) : ℚ) =
        ((1 : ℚ) / s) * ∑ e ∈ s.divisors, (moebius (s / e) : ℚ) * term e 0 := by
      dsimp [term]; simp only [zero_mul, Nat.sub_zero, Nat.choose_self, Nat.cast_one, one_mul,
        ← Finset.sum_mul, sum_moebius_div_eq_ite s]; by_cases hs1 : s = 1 <;> simp [hs1]
    rw [hdiag, hr0, ← mul_add, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl
      fun e _ ↦ by rw [← mul_add, show Finset.range (k * e / ℓ + 1) = insert 0
        (Finset.Icc 1 (k * e / ℓ)) by ext (_ | r) <;> simp, Finset.sum_insert (by simp), add_comm]
  · rw [ite_eq_right hdvd, zero_mul, ite_eq_right (fun h : s = 1 ↦ hdvd (h ▸ one_dvd ℓ)),
      Nat.cast_zero, add_zero]; exact Finset.sum_eq_zero fun r _ ↦ by
      rw [initialCycleCount_diag_of_not_dvd (by omega) hdvd r, Nat.cast_zero, zero_mul]
/-- `Ring.choose` formulation of the exact closed form for $C^{(\ell,s)}_{n,k}$ in $\mathbb{Q}$. -/
theorem initialCycleCount_eq_exactForm_ringChoose {ℓ s n k : ℕ} (hℓ1 : 1 < ℓ) (hs : 1 ≤ s)
    (hℓ : ℓ ≤ n) (hk : 1 ≤ k) : (initialCycleCount ℓ s n k hℓ : ℚ) =
      (if s ∣ ℓ then (1 : ℚ) / s else 0) * ∑ e ∈ s.divisors, (moebius (s / e) : ℚ) *
        ∑ r ∈ Finset.range (k * e / ℓ + 1), Ring.choose ((e : ℚ) + r - 1) (e - 1) *
          Ring.choose ((k : ℚ) - r * ((ℓ / e : ℕ) : ℚ) + n - ℓ - 1) (k - r * (ℓ / e)) := by
  rw [initialCycleCount_eq_exactForm hℓ1 hs hℓ hk]; by_cases hdvd : s ∣ ℓ
  · rw [ite_eq_left hdvd]; congr 1; refine Finset.sum_congr rfl fun e he ↦ ?_; congr 1
    have he_pos := Nat.pos_of_mem_divisors he
    have hqe := Nat.div_mul_cancel (dvd_trans (Nat.dvd_of_mem_divisors he) hdvd)
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrq_le : r * (ℓ / e) ≤ k := Nat.le_of_mul_le_mul_right (by
      have h1 := (Nat.le_div_iff_mul_le (by omega : 0 < ℓ)).mp (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hr)); rw [← hqe] at h1; linarith) he_pos
    rw [show (e : ℚ) + r - 1 = ((e + r - 1 : ℕ) : ℚ) by
      push_cast [Nat.cast_sub (by omega : 1 ≤ e + r)]; ring, Ring.choose_natCast (R := ℚ)]
    congr 1; let m := k - r * (ℓ / e); by_cases hm0 : m = 0 ∧ n = ℓ
    · rw [hm0.2, show k = r * (ℓ / e) by omega]; simp
    · rw [show (k : ℚ) - r * ((ℓ / e : ℕ) : ℚ) + n - ℓ - 1 = ((m + n - ℓ - 1 : ℕ) : ℚ) by
        rw [Nat.cast_sub (by omega : 1 ≤ m + n - ℓ), show m + n - ℓ = m + (n - ℓ) by omega]
        dsimp [m]; push_cast [Nat.cast_sub hrq_le, Nat.cast_sub hℓ]; ring]
      exact (Ring.choose_natCast (R := ℚ) _ _).symm
  · simp [hdvd]
/-- Specialization of `initialCycleCount_eq_exactForm` at $s = 1$. -/
theorem fixCount_permSymTensorPower_initialCycle {ℓ n k : ℕ} (hℓ1 : 1 < ℓ) (hℓ : ℓ ≤ n)
    (hk : 1 ≤ k) : fixCount (permSymTensorPower (initialCycle n ℓ hℓ) k) =
      ∑ r ∈ Finset.range (k / ℓ + 1), (k - r * ℓ + n - ℓ - 1).choose (k - r * ℓ) := by
  apply Nat.cast_injective (R := ℚ); rw [← cycleCount_one_eq_fixCount, ← initialCycleCount_def,
    initialCycleCount_eq_exactForm hℓ1 le_rfl hℓ hk]; simp [Nat.divisors_one]
/-- Formal bivariate generating series $\mathcal{F}_{s,\ell}(x,y)$ in `MvPowerSeries (Fin 2) ℚ`. -/
def cycleCountGenSeries (s ℓ : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun m ↦ if h : ℓ ≤ m 0 ∧ 1 ≤ m 1 then (initialCycleCount ℓ s (m 0) (m 1) h.1 : ℚ) else 0
/-- Function-level unfolding of `cycleCountGenSeries`. -/
theorem cycleCountGenSeries_def (s ℓ : ℕ) : cycleCountGenSeries s ℓ = fun m ↦
    if h : ℓ ≤ m 0 ∧ 1 ≤ m 1 then (initialCycleCount ℓ s (m 0) (m 1) h.1 : ℚ) else 0 := by rfl
/-- Coefficient of $x^{m_0} y^{m_1}$ in `cycleCountGenSeries s ℓ`. -/
@[simp, grind =] theorem coeff_cycleCountGenSeries (s ℓ : ℕ) (m : Fin 2 →₀ ℕ) : coeff m
    (cycleCountGenSeries s ℓ) = if h : ℓ ≤ m 0 ∧ 1 ≤ m 1 then (initialCycleCount ℓ s (m 0) (m 1)
      h.1 : ℚ) else 0 := by rfl
/-- Boundary generating series $\mathcal{A}_{s,\ell}(x,y)$ in `MvPowerSeries (Fin 2) ℚ`. -/
def cycleCountBoundaryK (s ℓ : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun m ↦ if m 0 = ℓ ∧ 1 ≤ m 1 then (initialCycleCount ℓ s ℓ (m 1) le_rfl : ℚ) else 0
/-- Function-level unfolding of `cycleCountBoundaryK`. -/
theorem cycleCountBoundaryK_def (s ℓ : ℕ) : cycleCountBoundaryK s ℓ =
    fun m ↦ if m 0 = ℓ ∧ 1 ≤ m 1 then (initialCycleCount ℓ s ℓ (m 1) le_rfl : ℚ) else 0 := by rfl
/-- Coefficient of $x^{m_0} y^{m_1}$ in `cycleCountBoundaryK s ℓ`. -/
@[simp, grind =] theorem coeff_cycleCountBoundaryK (s ℓ : ℕ) (m : Fin 2 →₀ ℕ) : coeff m
    (cycleCountBoundaryK s ℓ) = if m 0 = ℓ ∧ 1 ≤ m 1 then (initialCycleCount ℓ s ℓ (m 1) le_rfl :
      ℚ) else 0 := by rfl
/-- Boundary generating series $\mathcal{B}_{s,\ell}(x,y)$ in `MvPowerSeries (Fin 2) ℚ`. -/
def cycleCountBoundaryN (s ℓ : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun m ↦ if h : ℓ ≤ m 0 ∧ m 1 = 1 then (initialCycleCount ℓ s (m 0) 1 h.1 : ℚ) else 0
/-- Function-level unfolding of `cycleCountBoundaryN`. -/
theorem cycleCountBoundaryN_def (s ℓ : ℕ) : cycleCountBoundaryN s ℓ =
    fun m ↦ if h : ℓ ≤ m 0 ∧ m 1 = 1 then (initialCycleCount ℓ s (m 0) 1 h.1 : ℚ) else 0 := by rfl
/-- Coefficient of $x^{m_0} y^{m_1}$ in `cycleCountBoundaryN s ℓ`. -/
@[simp, grind =] theorem coeff_cycleCountBoundaryN (s ℓ : ℕ) (m : Fin 2 →₀ ℕ) : coeff m
    (cycleCountBoundaryN s ℓ) = if h : ℓ ≤ m 0 ∧ m 1 = 1 then (initialCycleCount ℓ s (m 0) 1 h.1 :
      ℚ) else 0 := by rfl
private noncomputable def p2 (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
@[simp] private theorem p2_zero (a b : ℕ) : p2 a b 0 = a := by simp [p2]
@[simp] private theorem p2_one (a b : ℕ) : p2 a b 1 = b := by simp [p2]
private theorem ext_p2 {φ ψ : MvPowerSeries (Fin 2) ℚ} (h : ∀ n k, coeff (p2 n k) φ =
    coeff (p2 n k) ψ) : φ = ψ := by
  ext m; rw [show m = p2 (m 0) (m 1) by ext j; fin_cases j <;> simp [p2]]; exact h _ _
private theorem coeff_p2_X0_X1_mul (a b n k : ℕ) (φ : MvPowerSeries (Fin 2) ℚ) :
    coeff (p2 n k) ((X 0 : MvPowerSeries (Fin 2) ℚ) ^ a * X 1 ^ b * φ) =
      if a ≤ n ∧ b ≤ k then coeff (p2 (n - a) (k - b)) φ else 0 := by
  have hle : p2 a b ≤ p2 n k ↔ a ≤ n ∧ b ≤ k := by simp [Finsupp.le_def, Fin.forall_fin_two, p2]
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, mul_one, show Finsupp.single (0 : Fin 2) a +
    Finsupp.single 1 b = p2 a b from rfl, coeff_monomial_mul, one_mul, show p2 n k - p2 a b =
    p2 (n - a) (k - b) by ext j; fin_cases j <;> simp [p2]]; simp only [hle]
private theorem coeff_p2_one (n k : ℕ) : coeff (p2 n k) (1 : MvPowerSeries (Fin 2) ℚ) =
    if n = 0 ∧ k = 0 then 1 else 0 := by
  have hz : p2 n k = 0 ↔ n = 0 ∧ k = 0 := by simp [DFunLike.ext_iff, Fin.forall_fin_two, p2]
  simp only [coeff_one, hz]
private theorem coeff_p2_X0_X1_one (a b n k : ℕ) : coeff (p2 n k) ((X 0 : MvPowerSeries (Fin 2) ℚ)
    ^ a * X 1 ^ b * 1) = if n = a ∧ k = b then 1 else 0 := by
  rw [coeff_p2_X0_X1_mul, coeff_p2_one]; split_ifs <;> first | omega | rfl
private def cVal (ℓ s n k : ℕ) : ℚ := if h : ℓ ≤ n then (initialCycleCount ℓ s n k h : ℚ) else 0
private theorem coeff_p2_gen (s ℓ n k : ℕ) : coeff (p2 n k) (cycleCountGenSeries s ℓ) =
    if 1 ≤ k then cVal ℓ s n k else 0 := by
  rw [coeff_cycleCountGenSeries, p2_zero, p2_one]; dsimp [cVal]; split_ifs <;> tauto
private theorem coeff_p2_bK (s ℓ n k : ℕ) : coeff (p2 n k) (cycleCountBoundaryK s ℓ) =
    if n = ℓ ∧ 1 ≤ k then cVal ℓ s ℓ k else 0 := by
  rw [coeff_cycleCountBoundaryK, p2_zero, p2_one]; dsimp [cVal]; rw [dite_eq_left le_rfl]
private theorem coeff_p2_bN (s ℓ n k : ℕ) : coeff (p2 n k) (cycleCountBoundaryN s ℓ) =
    if k = 1 then cVal ℓ s n 1 else 0 := by
  rw [coeff_cycleCountBoundaryN, p2_zero, p2_one]; dsimp [cVal]; split_ifs <;> tauto
private def invOneSubYPow (q e : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun m ↦ if m 0 = 0 ∧ q ∣ m 1 then ((m 1 / q + e - 1).choose (m 1 / q) : ℚ) else 0
private theorem invOneSubYPow_eq_inv {q : ℕ} (hq : 1 ≤ q) (e : ℕ) :
    ((1 - (X 1 : MvPowerSeries (Fin 2) ℚ) ^ q) ^ e)⁻¹ = invOneSubYPow q e := by
  have hmul : ∀ d, invOneSubYPow q d * (1 - (X 1 : MvPowerSeries (Fin 2) ℚ) ^ q) ^ d = 1 := by
    intro d; induction d with
    | zero =>
      rw [pow_zero, mul_one]; refine ext_p2 fun n k ↦ ?_; rw [coeff_p2_one]
      dsimp only [coeff_apply, invOneSubYPow]; rw [p2_zero, p2_one]; rcases k with _ | k'
      · by_cases hn : n = 0 <;> simp [hn]
      · rw [ite_eq_right (by omega : ¬(n = 0 ∧ k' + 1 = 0))]; by_cases hc : n = 0 ∧ q ∣ k' + 1
        · rw [ite_eq_left hc, Nat.add_zero, Nat.choose_eq_zero_of_lt (Nat.sub_lt (Nat.div_pos
            (Nat.le_of_dvd (Nat.succ_pos k') hc.2) hq) Nat.zero_lt_one), Nat.cast_zero]
        · rw [ite_eq_right hc]
    | succ d ih =>
      have hstep : invOneSubYPow q (d + 1) * (1 - (X 1 : MvPowerSeries (Fin 2) ℚ) ^ q) =
          invOneSubYPow q d := by
        refine ext_p2 fun n k ↦ ?_; rw [show invOneSubYPow q (d + 1) * (1 - X 1 ^ q) =
          invOneSubYPow q (d + 1) - X 0 ^ 0 * X 1 ^ q * invOneSubYPow q (d + 1) by ring, map_sub,
          coeff_p2_X0_X1_mul]; dsimp only [coeff_apply, invOneSubYPow]
        simp only [zero_le, true_and, tsub_zero, p2_zero, p2_one]; by_cases hn : n = 0
        · by_cases hqk : q ∣ k
          · obtain ⟨c, rfl⟩ := hqk; rcases c with _ | c
            · simp [hn, show ¬ q ≤ 0 by omega]
            · rw [ite_eq_left ⟨hn, c + 1, rfl⟩, ite_eq_left (by nlinarith : q ≤ q * (c + 1)),
                show q * (c + 1) - q = q * c by rw [mul_add, mul_one, Nat.add_sub_cancel],
                ite_eq_left ⟨hn, c, rfl⟩, ite_eq_left ⟨hn, c + 1, rfl⟩, Nat.mul_div_right _ hq,
                Nat.mul_div_right _ hq, show c + 1 + (d + 1) - 1 = c + d + 1 by omega, show
                c + 1 + d - 1 = c + d by omega, show c + (d + 1) - 1 = c + d by omega,
                Nat.choose_succ_succ' (c + d) c]; push_cast; ring
          · have hnd : q ≤ k → ¬ q ∣ k - q := fun hle ⟨c, hc⟩ ↦ hqk ⟨c + 1, by
              rw [mul_add, mul_one, ← hc, Nat.sub_add_cancel hle]⟩
            by_cases hle : q ≤ k <;> simp [hqk, hle, hnd]
        · simp [hn]
      rw [pow_succ', ← mul_assoc, hstep, ih]
  have hnz : constantCoeff ((1 - (X 1 : MvPowerSeries (Fin 2) ℚ) ^ q) ^ e) ≠ 0 := by
    rw [map_pow, map_sub, map_one, map_pow, constantCoeff_X, zero_pow (by omega)]
    norm_num
  exact ((MvPowerSeries.eq_inv_iff_mul_eq_one hnz).mpr (hmul e)).symm
/-- Simplified closed form for $\mathcal{A}_{s,\ell}(x,y)$ without $[s = \ell]x^\ell y$. -/
theorem cycleCountBoundaryK_eq_closedForm_simple {s ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hs : 1 ≤ s) :
    let x : MvPowerSeries (Fin 2) ℚ := X 0; let y : MvPowerSeries (Fin 2) ℚ := X 1
    cycleCountBoundaryK s ℓ = (if s ∣ ℓ then C ((s : ℚ)⁻¹) else 0) * x ^ ℓ *
      ∑ e ∈ s.divisors, C (moebius (s / e) : ℚ) * (((1 - y ^ (ℓ / e)) ^ e)⁻¹ - 1) := by
  intro x y; by_cases hdvd : s ∣ ℓ
  · rw [ite_eq_left hdvd]; refine ext_p2 fun n k ↦ ?_; rw [coeff_cycleCountBoundaryK,
      show C (s : ℚ)⁻¹ * x ^ ℓ = X 0 ^ ℓ * X 1 ^ 0 * C (s : ℚ)⁻¹ by dsimp [x]; ring, mul_assoc,
      coeff_p2_X0_X1_mul, coeff_C_mul, map_sum]; simp only [p2_zero, p2_one, zero_le, and_true,
      tsub_zero]
    have hterm : ∀ e ∈ s.divisors, ∀ a : ℕ, coeff (p2 a k) (C (moebius (s / e) : ℚ) *
          (((1 - y ^ (ℓ / e)) ^ e)⁻¹ - 1)) = (moebius (s / e) : ℚ) * if a = 0 ∧ 1 ≤ k ∧
          (ℓ / e) ∣ k then ((e + k / (ℓ / e) - 1).choose (e - 1) : ℚ) else 0 := fun e he a ↦ by
      have he_pos := Nat.pos_of_mem_divisors he; rw [coeff_C_mul, invOneSubYPow_eq_inv
        (Nat.div_pos (Nat.le_of_dvd hℓ (dvd_trans (Nat.dvd_of_mem_divisors he) hdvd)) he_pos) e,
        map_sub, coeff_p2_one]; dsimp only [coeff_apply, invOneSubYPow]; congr 1
      rw [p2_zero, p2_one, Nat.add_sub_assoc he_pos, Nat.choose_symm_add, ← Nat.add_sub_assoc
        he_pos, add_comm]; rcases k with _ | _ <;> (by_cases ha : a = 0 <;> simp [ha])
    by_cases hle : ℓ ≤ n
    · rw [ite_eq_left hle, Finset.sum_congr rfl fun e he ↦ hterm e he (n - ℓ)]
      by_cases hn : n = ℓ ∧ 1 ≤ k
      · rw [ite_eq_left hn, initialCycleCount_diag_eq_div_sum_divisors hℓ hs k, ite_eq_left hdvd,
          one_div]; simp [show n - ℓ = 0 by omega, hn.2]
      · rw [ite_eq_right hn, Finset.sum_eq_zero fun e _ ↦ by
          rw [ite_eq_right (fun h ↦ hn ⟨by omega, h.2.1⟩), mul_zero], mul_zero]
    · rw [ite_eq_right hle, ite_eq_right (by omega)]
  · rw [ite_eq_right hdvd, zero_mul, zero_mul]; refine ext_p2 fun n k ↦ ?_
    rw [coeff_cycleCountBoundaryK, coeff_zero, p2_zero, p2_one,
      initialCycleCount_diag_of_not_dvd hℓ hdvd k, Nat.cast_zero, ite_self]
/-- Repaired closed form for $\mathcal{A}_{s,\ell}(x,y)$ in `MvPowerSeries (Fin 2) ℚ`. -/
theorem cycleCountBoundaryK_eq_closedForm {s ℓ : ℕ} (hℓ1 : 1 < ℓ) (hs1 : 1 ≤ s) :
    let x : MvPowerSeries (Fin 2) ℚ := X 0; let y : MvPowerSeries (Fin 2) ℚ := X 1
    cycleCountBoundaryK s ℓ = (if s = ℓ then x ^ ℓ * y else 0) +
      (if s ∣ ℓ then C ((s : ℚ)⁻¹) else 0) * x ^ ℓ * ∑ e ∈ s.divisors, C (moebius (s / e) : ℚ) *
        (((1 - y ^ (ℓ / e)) ^ e)⁻¹ - ∑ r ∈ Finset.range ((2 * e + ℓ - 1) / ℓ),
          C (((e + r - 1).choose (e - 1) : ℚ)) * y ^ (r * (ℓ / e))) := by
  intro x y; rw [cycleCountBoundaryK_eq_closedForm_simple (by omega) hs1]; by_cases hdvd : s ∣ ℓ
  · simp only [hdvd, ↓reduceIte]
    have hproper : ∀ e ∈ s.divisors, e ≠ ℓ → (2 * e + ℓ - 1) / ℓ = 1 := fun e he hne ↦ by
      have he_pos := Nat.pos_of_mem_divisors he
      obtain ⟨q, hq⟩ := dvd_trans (Nat.dvd_of_mem_divisors he) hdvd
      have : 2 ≤ q := by rcases q with _ | _ | _ <;> [omega; exact absurd (by omega) hne; omega]
      have h2e : 2 * e ≤ ℓ := by rw [hq]; nlinarith
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    by_cases hsℓ : s = ℓ
    · subst hsℓ; rw [ite_eq_left rfl]; let S : MvPowerSeries (Fin 2) ℚ :=
        ∑ e ∈ s.divisors, C (moebius (s / e) : ℚ) * (((1 - y ^ (s / e)) ^ e)⁻¹ - 1)
      have hrhs : (∑ e ∈ s.divisors, C (moebius (s / e) : ℚ) * (((1 - y ^ (s / e)) ^ e)⁻¹ -
            ∑ r ∈ Finset.range ((2 * e + s - 1) / s), C (((e + r - 1).choose (e - 1) : ℚ)) *
              y ^ (r * (s / e)))) = S - C (s : ℚ) * y := by
        rw [Finset.sum_congr rfl fun e he ↦ show _ = C (moebius (s / e) : ℚ) *
            (((1 - y ^ (s / e)) ^ e)⁻¹ - 1) - if s = e then C (s : ℚ) * y else 0 from by
          by_cases hes : e = s
          · subst hes; rw [ite_eq_left rfl, Nat.div_eq_of_lt_le (by omega : 2 * e ≤ 2 * e + e - 1)
              (by omega), Finset.sum_range_succ, Finset.sum_range_one, Nat.div_self (by omega),
              moebius_apply_one, show (e + 1 - 1).choose (e - 1) = e by
                simpa [show e - 1 + 1 = e by omega] using Nat.choose_succ_self_right (e - 1)]
            simp only [Nat.add_zero, Nat.choose_self, Nat.cast_one, map_one, pow_zero, mul_one,
              one_mul, pow_one, Int.cast_one]; ring
          · rw [ite_eq_right (Ne.symm hes), sub_zero, hproper e he hes, Finset.sum_range_one]
            simp [Nat.choose_self], Finset.sum_sub_distrib, Finset.sum_ite_eq,
          ite_eq_left (Nat.mem_divisors_self s (by omega))]
      rw [hrhs]; change C (s : ℚ)⁻¹ * x ^ s * S = _
      linear_combination (x ^ s * y) * (by rw [← map_mul, inv_mul_cancel₀ (by positivity),
        map_one] : (C (s : ℚ)⁻¹ : MvPowerSeries (Fin 2) ℚ) * C (s : ℚ) = 1)
    · rw [ite_eq_right hsℓ, zero_add]; congr 1; refine Finset.sum_congr rfl fun e he ↦ ?_; congr 1
      have hs_lt := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hsℓ
      rw [hproper e he (by have := Nat.divisor_le he; omega), Finset.sum_range_one]
      simp [Nat.choose_self]; rfl
  · simp [hdvd, show s ≠ ℓ from fun h ↦ hdvd (h ▸ dvd_rfl)]
/-- Repaired closed form for $\mathcal{B}_{s,\ell}(x,y)$ in `MvPowerSeries (Fin 2) ℚ`. -/
theorem cycleCountBoundaryN_eq_closedForm {s ℓ : ℕ} (hℓ1 : 1 < ℓ) :
    let x : MvPowerSeries (Fin 2) ℚ := X 0; let y : MvPowerSeries (Fin 2) ℚ := X 1
    cycleCountBoundaryN s ℓ = (if s = ℓ then x ^ ℓ * y * (1 - x)⁻¹ else 0) +
      (if s = 1 then x ^ (ℓ + 1) * y * ((1 - x) ^ 2)⁻¹ else 0) := by
  intro x y; let B := cycleCountBoundaryN s ℓ
  have hc1 : constantCoeff (1 - x) ≠ 0 := by rw [map_sub, map_one, constantCoeff_X]; norm_num
  have hcB : ∀ m, cVal ℓ s m 1 = if ℓ ≤ m then if s = ℓ then 1 else if s = 1 then
      ((m - ℓ : ℕ) : ℚ) else 0 else 0 := fun m ↦ by
    dsimp [cVal]; by_cases hm : ℓ ≤ m
    · rw [dite_eq_left hm, ite_eq_left hm, initialCycleCount_k_one hm hℓ1 s]; split_ifs <;> simp
    · rw [dite_eq_right hm, ite_eq_right hm]
  by_cases hsℓ : s = ℓ
  · rw [ite_eq_left hsℓ, ite_eq_right (by omega : s ≠ 1), add_zero,
      MvPowerSeries.eq_mul_inv_iff_mul_eq hc1]; refine ext_p2 fun n k ↦ ?_
    rw [show B * (1 - x) = B - X 0 ^ 1 * X 1 ^ 0 * B by dsimp [x]; ring, map_sub, coeff_p2_bN,
      coeff_p2_X0_X1_mul, coeff_p2_bN, show x ^ ℓ * y = X 0 ^ ℓ * X 1 ^ 1 * 1 by dsimp [x, y]; ring,
      coeff_p2_X0_X1_one]; simp only [zero_le, and_true, tsub_zero]; rw [hcB, hcB]
    simp only [hsℓ, ↓reduceIte]; split_ifs <;> first | omega | ring
  · rw [ite_eq_right hsℓ, zero_add]; by_cases hs1 : s = 1
    · subst hs1; have hne1 : (1 : ℕ) ≠ ℓ := by omega
      have hc2 : constantCoeff ((1 - x) ^ 2) ≠ 0 := by
        rw [map_pow]; exact pow_ne_zero 2 hc1
      rw [ite_eq_left rfl, MvPowerSeries.eq_mul_inv_iff_mul_eq hc2]
      refine ext_p2 fun n k ↦ ?_
      rw [show B * (1 - x) ^ 2 = B - (X 0 ^ 1 * X 1 ^ 0 * B + X 0 ^ 1 * X 1 ^ 0 * B) +
          X 0 ^ 2 * X 1 ^ 0 * B by dsimp [x]; ring, map_add, map_sub, map_add, coeff_p2_bN,
        coeff_p2_X0_X1_mul, coeff_p2_X0_X1_mul, coeff_p2_bN, coeff_p2_bN, show x ^ (ℓ + 1) * y =
          X 0 ^ (ℓ + 1) * X 1 ^ 1 * 1 by dsimp [x, y]; ring, coeff_p2_X0_X1_one]
      simp only [zero_le, and_true, tsub_zero]; rw [hcB, hcB, hcB]
      by_cases hk1 : k = 1 <;> [simp only [hk1, hne1, ↓reduceIte]; simp [hk1]]
      by_cases h2 : ℓ + 2 ≤ n
      · simp only [show 1 ≤ n by omega, show ℓ ≤ n by omega, show ℓ ≤ n - 1 by omega, show
          2 ≤ n by omega, show ℓ ≤ n - 2 by omega, show ¬(n = ℓ + 1 ∧ True) by omega, ↓reduceIte]
        push_cast [Nat.cast_sub (by omega : ℓ ≤ n), Nat.cast_sub (by omega : ℓ ≤ n - 1),
          Nat.cast_sub (by omega : ℓ ≤ n - 2), Nat.cast_sub (by omega : 1 ≤ n),
          Nat.cast_sub (by omega : 2 ≤ n)]; ring
      · by_cases h1' : n = ℓ + 1
        · subst h1'; simp
        · simp only [show ¬ℓ ≤ n - 1 by omega, ↓reduceIte, ite_self, add_zero, sub_zero,
            show ¬ℓ ≤ n - 2 by omega, h1', and_true, ite_eq_right_iff, Nat.cast_eq_zero]
          intro hln; omega
    · rw [ite_eq_right hs1]; refine ext_p2 fun n k ↦ ?_
      rw [coeff_p2_bN, coeff_zero, hcB]; split_ifs <;> simp_all
/-- Rational bivariate generating-function identity for $\mathcal{F}_{s,\ell}(x,y)$. -/
theorem cycleCountGenSeries_eq_closedForm {s ℓ : ℕ} (hℓ1 : 1 < ℓ) :
    let x : MvPowerSeries (Fin 2) ℚ := X 0; let y : MvPowerSeries (Fin 2) ℚ := X 1
    cycleCountGenSeries s ℓ = (cycleCountBoundaryK s ℓ * (1 - y) + cycleCountBoundaryN s ℓ * (1 - x)
      - (if s = ℓ then x ^ ℓ * y else 0)) * (1 - x - y)⁻¹ := by
  intro x y; let G := cycleCountGenSeries s ℓ; let A := cycleCountBoundaryK s ℓ
  let B := cycleCountBoundaryN s ℓ; rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by
    rw [map_sub, map_sub, map_one, constantCoeff_X, constantCoeff_X]; norm_num)]
  refine ext_p2 fun n k ↦ ?_
  rw [show G * (1 - x - y) = G - X 0 ^ 1 * X 1 ^ 0 * G - X 0 ^ 0 * X 1 ^ 1 * G by
      dsimp [x, y]; ring, show A * (1 - y) + B * (1 - x) =
      A - X 0 ^ 0 * X 1 ^ 1 * A + B - X 0 ^ 1 * X 1 ^ 0 * B by dsimp [x, y]; ring, map_sub,
    map_sub, map_sub, map_sub, map_add, map_sub, coeff_p2_gen, coeff_p2_X0_X1_mul,
    coeff_p2_X0_X1_mul, coeff_p2_bK, coeff_p2_X0_X1_mul, coeff_p2_bN, coeff_p2_X0_X1_mul,
    coeff_p2_gen, coeff_p2_gen, coeff_p2_bK, coeff_p2_bN, show coeff (p2 n k)
      (if s = ℓ then x ^ ℓ * y else 0) = if s = ℓ ∧ n = ℓ ∧ k = 1 then 1 else 0 by
      by_cases hsℓ : s = ℓ
      · rw [ite_eq_left hsℓ, show x ^ ℓ * y = X 0 ^ ℓ * X 1 ^ 1 * 1 by dsimp [x, y]; ring,
          coeff_p2_X0_X1_one]; simp [hsℓ]
      · simp [hsℓ]]; simp only [zero_le, true_and, and_true, tsub_zero]
  have hc_lt : ∀ a b, a < ℓ → cVal ℓ s a b = 0 := fun a b h ↦ dite_eq_right (by omega)
  by_cases hn : n < ℓ
  · rw [hc_lt n k hn, hc_lt n (k - 1) hn, hc_lt n 1 hn, hc_lt (n - 1) k (by omega),
      hc_lt (n - 1) 1 (by omega)]; split_ifs <;> first | omega | ring
  · rcases k with _ | _ | k''
    · simp
    · by_cases hn_eq : n = ℓ
      · subst hn_eq; rw [hc_lt (n - 1) 1 (by omega), show cVal n s n 1 = if s = n then 1 else 0 by
          dsimp [cVal]; rw [dite_eq_left le_rfl, initialCycleCount_k_one le_rfl hℓ1 s]
          by_cases hsn : s = n <;> [simp [hsn]; (by_cases hs1 : s = 1 <;> simp [hsn, hs1])]]
        split_ifs <;> first | omega | ring
      · split_ifs <;> first | omega | ring
    · by_cases hn_eq : n = ℓ
      · subst hn_eq; rw [hc_lt (n - 1) (k'' + 1 + 1) (by omega), hc_lt (n - 1) 1 (by omega)]
        split_ifs <;> first | omega | ring
      · have hc_rec : cVal ℓ s n (k'' + 1 + 1) =
            cVal ℓ s (n - 1) (k'' + 1 + 1) + cVal ℓ s n (k'' + 1) := by
          dsimp [cVal]; rw [dite_eq_left (by omega), dite_eq_left (by omega),
            dite_eq_left (by omega), initialCycleCount_add_rec (by omega) (by omega)
              (Nat.succ_pos _), Nat.cast_add]; rfl
        simp only [Nat.add_sub_cancel]; rw [hc_rec]; split_ifs <;> first | omega | ring
end Papers.arxiv_2605_27214
