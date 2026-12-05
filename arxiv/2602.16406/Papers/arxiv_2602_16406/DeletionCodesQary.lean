module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge,
   "Bounds and Constructions of Codes for Ordered Composite DNA Sequences", arXiv:2602.16406
   (v1), https://arxiv.org/abs/2602.16406. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2602_16406.Defs
public import Papers.arxiv_2602_16406.DeletionCodes
public import Papers.arxiv_2602_16406.DeletionCodesMarker
public import Papers.arxiv_2602_16406.VandermondeSchur

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonbinary Composite-Deletion Correcting Codes

Formalization of Section 5.3 of *Bounds and Constructions of Codes for Ordered Composite DNA
Sequences* (`arXiv:2602.16406v1`):
1. **Differential VT single-deletion recovery modulo `q * n`** (`Tuan2024IT`, Theorem 3):
   differential sequence `psiSeq`, uniqueness `psi_vt_single_deletion_unique`, and computable
   decoder `psiVTDecodeMod`.
2. **`q`-ary `1`-CDCC** (`Theorem 5.4`): code `codeQOneCDCC` modulo `q * n`, proof of
   `IsTotalDelCDCC 1` and `IsTChannelDelCDCC (fun _ ↦ 1)`, and pigeonhole redundancy bound
   `≤ log_{Q_{q,k}}(q * n)`.
3. **`q`-ary marker-based systematic `1`-CDCC** (unlabelled theorem, `φ_3^D`): `phiThreeD`,
   `codePhiThreeD`, proof of `IsTotalDelCDCC 1` and `IsTChannelDelCDCC (fun _ ↦ 1)`, and exact
   redundancy `2 + ⌈log_{Q_{q,k}}(q * m)⌉`.
4. **`q`-ary `t-(1,...,1)`-CDCC** (`Theorem 5.6`): code `codeQT1CDCC` modulo prime
   `p > max{k - 1, q * n}`, Vandermonde inversion over `ZMod p`, and pigeonhole redundancy bound
   `≤ t * log_{Q_{q,k}}(p)`.
5. **`q`-ary marker-based systematic `t-(1,...,1)`-CDCC** (`Construction 5.2` and `Theorem 5.7`):
   `phiFourD`, `codePhiFourD`, proof of `IsTChannelDelCDCC (fun _ ↦ 1)` via
   `VandermondeSchur.lean`, and exact redundancy `2t + t * ⌈log_{Q_{q,k}}(p)⌉`.

## Main declarations

* `psiSeq`, `psiSeq_injective`, `sum_finVT_psiSeq_zmod`, `psi_vt_single_deletion_unique`,
  `psiVTDecodeMod`, `psiVTDecodeMod_eq`: differential transform $\psi$ and single-deletion
  uniqueness/decoding modulo $q n$.
* `codeQOneCDCC`, `isTotalDelCDCC_codeQOneCDCC`, `isTChannelDelCDCC_codeQOneCDCC`,
  `exists_codeQOneCDCC_redundancy_le`: Theorem 5.4.
* `phiThreeDSyn`, `phiThreeD`, `codePhiThreeD`, `phiThreeD_injective`,
  `isTotalDelCDCC_codePhiThreeD`, `isTChannelDelCDCC_codePhiThreeD`,
  `codeRedundancy_codePhiThreeD`: marker-based $1$-CDCC $\mathcal{C}_3^D$.
* `overlinePsiVT`, `codeQT1CDCC`, `isTChannelDelCDCC_codeQT1CDCC`,
  `exists_codeQT1CDCC_redundancy_le`: Theorem 5.6.
* `phiFourDSyn`, `phiFourD`, `codePhiFourD`, `phiFourD_injective`,
  `isTChannelDelCDCC_codePhiFourD`, `codeRedundancy_codePhiFourD`: Construction 5.2 and Theorem 5.7.

## Source correspondence

* `main.tex`, Section 5.3 (`\label{sec_qaryCDCC}`, lines
  1207–1285):
  * `\psi` and `Tuan2024IT` Theorem 3 (lines 1211–1223): `psiSeq`,
    `psi_vt_single_deletion_unique`, `psiVTDecodeMod`.
  * Theorem 5.4 (`\label{thm_q1cdcc}`, lines 1226–1232): `codeQOneCDCC`,
    `isTotalDelCDCC_codeQOneCDCC`, `exists_codeQOneCDCC_redundancy_le`.
  * Unlabelled theorem (`\varphi_3^D`, lines 1234–1249): `phiThreeD`, `codePhiThreeD`,
    `isTotalDelCDCC_codePhiThreeD`, `codeRedundancy_codePhiThreeD`.
  * Theorem 5.6 (`\label{thm_qt1cdcc}`, lines 1251–1259): `overlinePsiVT`, `codeQT1CDCC`,
    `isTChannelDelCDCC_codeQT1CDCC`, `exists_codeQT1CDCC_redundancy_le`.
  * Construction 5.2 and Theorem 5.7 (`\label{construction_qt1cdcc}`, `\label{thm_qt1cdcc2}`,
    lines 1261–1284): `phiFourD`, `codePhiFourD`, `isTChannelDelCDCC_codePhiFourD`,
    `codeRedundancy_codePhiFourD`.
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset

/-! ### 1. Differential transform $\psi$ and single-deletion recovery mod $qn$ (`Tuan2024IT`) -/

section DifferentialVT

private def finToZMod {q : ℕ} (hq : 1 ≤ q) (a : Fin q) : ZMod q :=
  have : NeZero q := ⟨by omega⟩
  (a.val : ZMod q)

private lemma finToZMod_injective {q : ℕ} (hq : 1 ≤ q) : Function.Injective (finToZMod hq) := by
  have : NeZero q := ⟨by omega⟩
  intro a b h
  have hval := congrArg ZMod.val h
  simp only [finToZMod, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt,
    Nat.mod_eq_of_lt b.isLt] at hval
  exact Fin.ext hval

/-- Differential sequence $\psi(\mathbf{x}) \in \Sigma_q^n$ defined by
$\psi(\mathbf{x})[i] = \mathbf{x}[i] - \mathbf{x}[i+1] \pmod{q}$ for $i < n - 1$ and
$\psi(\mathbf{x})[n - 1] = \mathbf{x}[n - 1]$. -/
def psiSeq {q n : ℕ} (hq : 1 ≤ q) (x : Fin n → Fin q) : Fin n → Fin q :=
  have : NeZero q := ⟨by omega⟩
  fun i ↦
    if h : i.val + 1 < n then
      ⟨(((x i).val : ZMod q) - ((x ⟨i.val + 1, h⟩).val : ZMod q)).val, ZMod.val_lt _⟩
    else
      x i

private lemma finToZMod_psiSeq {q n : ℕ} (hq : 1 ≤ q) (x : Fin n → Fin q) (i : Fin n) :
    finToZMod hq (psiSeq hq x i) =
      if h : i.val + 1 < n then finToZMod hq (x i) - finToZMod hq (x ⟨i.val + 1, h⟩)
      else finToZMod hq (x i) := by
  have : NeZero q := ⟨by omega⟩
  by_cases h : i.val + 1 < n
  · simp [psiSeq, finToZMod, h]
  · simp [psiSeq, finToZMod, h]

/-- Injectivity of the differential transform `psiSeq`. -/
theorem psiSeq_injective {q n : ℕ} (hq : 1 ≤ q) : Function.Injective (psiSeq (n := n) hq) := by
  intro x y hxy
  suffices hdown : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val = d → x i = y i from
    funext fun i ↦ hdown (n - 1 - i.val) i rfl
  intro d
  induction d with
  | zero =>
    intro i hi
    have hnot : ¬ i.val + 1 < n := by have := i.isLt; omega
    have h1 := congrFun hxy i
    simpa [psiSeq, hnot] using h1
  | succ d ih =>
    intro i hi
    have hlt : i.val + 1 < n := by have := i.isLt; omega
    let i' : Fin n := ⟨i.val + 1, hlt⟩
    have hi'_eq : x i' = y i' := ih i' (by dsimp [i']; omega)
    have hpsi := congrArg (finToZMod hq) (congrFun hxy i)
    rw [finToZMod_psiSeq, finToZMod_psiSeq] at hpsi
    simp only [hlt, ↓reduceDIte] at hpsi
    have hsub : finToZMod hq (x i) = finToZMod hq (y i) := by
      have : finToZMod hq (x ⟨i.val + 1, hlt⟩) = finToZMod hq (y ⟨i.val + 1, hlt⟩) :=
        congrArg (finToZMod hq) hi'_eq
      linear_combination hpsi + this
    exact finToZMod_injective hq hsub

/-- Fundamental congruence $\mathrm{vt}(\psi(\mathbf{x})) \equiv \sum_{i=0}^{n-1} \mathbf{x}[i]
\pmod{q}$. -/
theorem sum_finVT_psiSeq_zmod {q n : ℕ} (hq : 1 ≤ q) (x : Fin n → Fin q) :
    have : NeZero q := ⟨by omega⟩
    ((finVT (psiSeq hq x) : ℕ) : ZMod q) = ∑ i : Fin n, ((x i).val : ZMod q) := by
  have : NeZero q := ⟨by omega⟩
  cases n with
  | zero => simp [finVT_def]
  | succ m =>
    rw [finVT_def]
    push_cast
    have hlhs :
        (∑ i : Fin (m + 1), (((i.val : ZMod q) + 1) * ((psiSeq hq x i).val : ZMod q))) =
          ∑ i : Fin (m + 1), (((i.val : ZMod q) + 1) * finToZMod hq (psiSeq hq x i)) := rfl
    rw [hlhs, Fin.sum_univ_castSucc]
    have hterm :
        (∑ i : Fin m, (((i.castSucc.val : ZMod q) + 1) *
            finToZMod hq (psiSeq hq x i.castSucc))) =
          (∑ i : Fin m, (((i.val : ZMod q) + 1) * ((x i.castSucc).val : ZMod q))) -
            ∑ i : Fin m, (((i.val : ZMod q) + 1) * ((x i.succ).val : ZMod q)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [finToZMod_psiSeq]
      have hi_lt : i.val + 1 < m + 1 := by omega
      simp only [Fin.val_castSucc, hi_lt, ↓reduceDIte]
      have hsucc : (⟨i.val + 1, hi_lt⟩ : Fin (m + 1)) = i.succ := Fin.ext rfl
      rw [hsucc, finToZMod, finToZMod]
      ring
    have hlast : finToZMod hq (psiSeq hq x (Fin.last m)) = ((x (Fin.last m)).val : ZMod q) := by
      rw [finToZMod_psiSeq]
      simp [finToZMod]
    have hcast_sum :
        (∑ i : Fin m, (((i.val : ZMod q) + 1) * ((x i.castSucc).val : ZMod q))) +
            (((Fin.last m).val : ZMod q) + 1) * ((x (Fin.last m)).val : ZMod q) =
          ∑ i : Fin (m + 1), (((i.val : ZMod q) + 1) * ((x i).val : ZMod q)) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have hsucc_sum :
        (∑ i : Fin (m + 1), (((i.val : ZMod q) + 1) * ((x i).val : ZMod q))) =
          ((x 0).val : ZMod q) +
            ∑ i : Fin m, (((i.val : ZMod q) + 2) * ((x i.succ).val : ZMod q)) := by
      rw [Fin.sum_univ_succ]
      congr 1
      · simp
      · congr 1
        funext i
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        ring
    rw [hterm, hlast]
    have hdiff :
        (∑ i : Fin m, (((i.val : ZMod q) + 2) * ((x i.succ).val : ZMod q))) -
          (∑ i : Fin m, (((i.val : ZMod q) + 1) * ((x i.succ).val : ZMod q))) =
          ∑ i : Fin m, ((x i.succ).val : ZMod q) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    calc
      (∑ i : Fin m, (((i.val : ZMod q) + 1) * ((x i.castSucc).val : ZMod q))) -
          (∑ i : Fin m, (((i.val : ZMod q) + 1) * ((x i.succ).val : ZMod q))) +
          (((Fin.last m).val : ZMod q) + 1) * ((x (Fin.last m)).val : ZMod q)
        = (∑ i : Fin (m + 1), (((i.val : ZMod q) + 1) * ((x i).val : ZMod q))) -
            (∑ i : Fin m, (((i.val : ZMod q) + 1) * ((x i.succ).val : ZMod q))) := by
          rw [← hcast_sum]; ring
      _ = ((x 0).val : ZMod q) + ∑ i : Fin m, ((x i.succ).val : ZMod q) := by
          rw [hsucc_sum, add_sub_assoc, hdiff]
      _ = ∑ i : Fin (m + 1), ((x i).val : ZMod q) := by rw [Fin.sum_univ_succ]

private def psiTailDiff {q n : ℕ} (hq : 1 ≤ q) (x y : Fin n → Fin q) (k : Fin n) : ℤ :=
  ∑ i : Fin n, if k ≤ i then ((psiSeq hq x i).val : ℤ) - ((psiSeq hq y i).val : ℤ) else 0

private lemma finVT_psiSeq_sub_eq {q n : ℕ} (hq : 1 ≤ q) (x y : Fin n → Fin q) :
    (finVT (psiSeq hq x) : ℤ) - (finVT (psiSeq hq y) : ℤ) =
      ∑ k : Fin n, psiTailDiff hq x y k := by
  rw [finVT_def, finVT_def]
  push_cast
  rw [← Finset.sum_sub_distrib]
  simp_rw [psiTailDiff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun k : Fin n ↦ k ≤ i) = Finset.Iic i := by ext; simp
  rw [hfilt, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
  push_cast
  ring

private lemma eq_of_psiTailDiff_eq_zero {q n : ℕ} (hq : 1 ≤ q) {x y : Fin n → Fin q}
    (hu : ∀ k : Fin n, psiTailDiff hq x y k = 0) : x = y := by
  apply psiSeq_injective hq
  ext i
  have hval : ((psiSeq hq x i).val : ℤ) = ((psiSeq hq y i).val : ℤ) := by
    by_cases hi : i.val + 1 < n
    · let i' : Fin n := ⟨i.val + 1, hi⟩
      have hi_lt : i < i' := Fin.lt_def.mpr (by simp [i'])
      have hsub : psiTailDiff hq x y i - psiTailDiff hq x y i' =
          ((psiSeq hq x i).val : ℤ) - ((psiSeq hq y i).val : ℤ) := by
        rw [psiTailDiff, psiTailDiff, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [not_le_of_gt hi_lt]
        · intro ℓ _ hℓi
          have hiff : i ≤ ℓ ↔ i' ≤ ℓ := by
            rw [Fin.le_def, Fin.le_def]; dsimp [i']; omega
          by_cases hle : i ≤ ℓ
          · rw [ite_eq_left hle, ite_eq_left (hiff.mp hle), sub_self]
          · rw [ite_eq_right hle, ite_eq_right (fun h ↦ hle (hiff.mpr h)), sub_self]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      rw [hu i, hu i', sub_zero] at hsub
      omega
    · have h1 := hu i
      rw [psiTailDiff, Finset.sum_eq_single i] at h1
      · simp only [le_refl, ↓reduceIte] at h1; omega
      · intro ℓ _ hℓi
        have hnot : ¬ i ≤ ℓ := by
          have := ℓ.isLt; have := Fin.val_ne_of_ne hℓi; rw [Fin.le_def]; omega
        simp [hnot]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
  exact Int.ofNat.inj hval

private lemma deleted_elem_eq_of_sum_zmod_eq {q n : ℕ} (hq : 1 ≤ q) {x y : Fin n → Fin q}
    {d₁ d₂ : Fin n} (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt y d₂)
    (hsum : have : NeZero q := ⟨by omega⟩
      (∑ i : Fin n, ((x i).val : ZMod q)) = ∑ i : Fin n, ((y i).val : ZMod q)) :
    x d₁ = y d₂ := by
  have : NeZero q := ⟨by omega⟩
  have hx := Fin.sum_univ_deleteIdx (fun i : Fin n ↦ ((x i).val : ZMod q)) d₁
  have hy := Fin.sum_univ_deleteIdx (fun i : Fin n ↦ ((y i).val : ZMod q)) d₂
  have hdel_sum :
      (∑ i : Fin (n - 1), ((x (Fin.deleteIdx d₁ i)).val : ZMod q)) =
        ∑ i : Fin (n - 1), ((y (Fin.deleteIdx d₂ i)).val : ZMod q) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi := congrFun hdel i
      rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply] at hi
      rw [hi]
  have hxd : ((x d₁).val : ZMod q) = ((y d₂).val : ZMod q) := by
    rw [← hx, ← hy, hdel_sum] at hsum
    exact add_left_cancel hsum
  exact finToZMod_injective hq hxd

private lemma int_dvd_of_zmod_eq_zero {q : ℕ} (hq : 1 ≤ q) (c : ℤ)
    (hc : have : NeZero q := ⟨by omega⟩; (c : ZMod q) = 0) : (q : ℤ) ∣ c := by
  have : NeZero q := ⟨by omega⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd c q).mp hc

private lemma psi_vt_single_deletion_unique_le {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    {x y : Fin n → Fin q}
    (hvt : (finVT (psiSeq (by omega) x) : ZMod (q * n)) =
      (finVT (psiSeq (by omega) y) : ZMod (q * n)))
    {d₁ d₂ : Fin n} (hd : d₁ ≤ d₂) (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt y d₂) :
    x = y := by
  have hq1 : 1 ≤ q := by omega
  have : NeZero q := ⟨by omega⟩
  have hqn_pos : 0 < q * n := Nat.mul_pos (by omega) (by omega)
  have hdvd_vt : (q * n : ℤ) ∣ (finVT (psiSeq hq1 x) : ℤ) - (finVT (psiSeq hq1 y) : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q * n)).mp (by push_cast; rw [hvt, sub_self])
  have hq_dvd_vt : (q : ℤ) ∣ (finVT (psiSeq hq1 x) : ℤ) - (finVT (psiSeq hq1 y) : ℤ) :=
    dvd_trans (dvd_mul_right (q : ℤ) (n : ℤ)) hdvd_vt
  have hsum_zmod : (∑ i : Fin n, ((x i).val : ZMod q)) = ∑ i : Fin n, ((y i).val : ZMod q) := by
    rw [← sum_finVT_psiSeq_zmod hq1 x, ← sum_finVT_psiSeq_zmod hq1 y]
    have hdiff_mod :
        (((finVT (psiSeq hq1 x) : ℤ) - (finVT (psiSeq hq1 y) : ℤ) : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_dvd_vt
    push_cast at hdiff_mod
    exact sub_eq_zero.mp hdiff_mod
  have hd_eq_val : x d₁ = y d₂ := deleted_elem_eq_of_sum_zmod_eq hq1 hdel hsum_zmod
  rcases eq_or_lt_of_le hd with rfl | hd_lt
  · have h1 := insertAt_deleteAt x d₁
    have h2 := insertAt_deleteAt y d₁
    rw [← h1, ← h2, hdel, hd_eq_val]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm_pos : 1 ≤ m := by
      have := d₁.isLt; have := d₂.isLt; have : d₁.val < d₂.val := hd_lt; omega
    have hxy_lt : ∀ j : Fin (m + 1), j.val < d₁.val → x j = y j := fun j hj ↦ by
      have hj_m : j.val < m := by have := d₁.isLt; omega
      let pos : Fin m := ⟨j.val, hj_m⟩
      have hpos := congrFun hdel pos
      rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, Fin.deleteIdx_succ,
        Fin.deleteIdx_succ] at hpos
      have h1 : pos.castSucc < d₁ := Fin.lt_def.mpr hj
      have h2 : pos.castSucc < d₂ := h1.trans hd_lt
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2] at hpos
      exact hpos
    have hxy_mid : ∀ j : Fin m, d₁.val ≤ j.val → j.val < d₂.val → x j.succ = y j.castSucc :=
      fun j hj1 hj2 ↦ by
        have hpos := congrFun hdel j
        rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, Fin.deleteIdx_succ,
          Fin.deleteIdx_succ] at hpos
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hj1),
          Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hj2)] at hpos
        exact hpos
    have hxy_gt : ∀ j : Fin (m + 1), d₂.val < j.val → x j = y j := fun j hj ↦ by
      have hj_pos : 1 ≤ j.val := by omega
      let pos : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hpos := congrFun hdel pos
      rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, Fin.deleteIdx_succ,
        Fin.deleteIdx_succ] at hpos
      have h2 : d₂ ≤ pos.castSucc := Fin.le_def.mpr (by dsimp [pos]; omega)
      have h1 : d₁ ≤ pos.castSucc := hd.trans h2
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2] at hpos
      have hsucc : pos.succ = j := Fin.ext (by dsimp [pos]; omega)
      rwa [hsucc] at hpos
    have hpsi_gt : ∀ i : Fin (m + 1), d₂ < i → psiSeq hq1 x i = psiSeq hq1 y i := fun i hi ↦ by
      have hi_val : d₂.val < i.val := hi
      apply finToZMod_injective hq1
      rw [finToZMod_psiSeq, finToZMod_psiSeq]
      by_cases hlt : i.val + 1 < m + 1
      · simp only [hlt, ↓reduceDIte]
        rw [hxy_gt i hi_val, hxy_gt ⟨i.val + 1, hlt⟩ (by dsimp; omega)]
      · simp only [hlt, ↓reduceDIte]
        rw [hxy_gt i hi_val]
    have hpsi_lt : ∀ i : Fin (m + 1), i.val + 1 < d₁.val → psiSeq hq1 x i = psiSeq hq1 y i :=
      fun i hi ↦ by
        have hlt : i.val + 1 < m + 1 := by have := d₁.isLt; omega
        apply finToZMod_injective hq1
        rw [finToZMod_psiSeq, finToZMod_psiSeq]
        simp only [hlt, ↓reduceDIte]
        rw [hxy_lt i (by omega), hxy_lt ⟨i.val + 1, hlt⟩ hi]
    have hpsi_mid : ∀ i : Fin (m + 1), d₁.val ≤ i.val → ∀ (hi2 : i.val + 1 < d₂.val),
        psiSeq hq1 y i = psiSeq hq1 x ⟨i.val + 1, lt_trans hi2 d₂.isLt⟩ := by
      intro i hi1 hi2
      have hi_m : i.val < m := by have := d₂.isLt; omega
      have hlt1 : i.val + 1 < m + 1 := by omega
      have hlt2 : i.val + 2 < m + 1 := by have := d₂.isLt; omega
      apply finToZMod_injective hq1
      rw [finToZMod_psiSeq, finToZMod_psiSeq]
      simp only [hlt1, hlt2, ↓reduceDIte]
      have h1 := hxy_mid ⟨i.val, hi_m⟩ hi1 (by dsimp; omega)
      have h2 := hxy_mid ⟨i.val + 1, by have := d₂.isLt; omega⟩ (by dsimp; omega) (by dsimp; omega)
      change finToZMod hq1 (y (⟨i.val, hi_m⟩ : Fin m).castSucc) -
          finToZMod hq1 (y (⟨i.val + 1, by have := d₂.isLt; omega⟩ : Fin m).castSucc) =
        finToZMod hq1 (x (⟨i.val, hi_m⟩ : Fin m).succ) -
          finToZMod hq1 (x (⟨i.val + 1, by have := d₂.isLt; omega⟩ : Fin m).succ)
      rw [h1, h2]
    let d₂_pred : Fin (m + 1) := ⟨d₂.val - 1, by have := d₂.isLt; omega⟩
    let c : ℤ := ((psiSeq hq1 x d₂).val : ℤ) - ((psiSeq hq1 y d₂_pred).val : ℤ) -
      ((psiSeq hq1 y d₂).val : ℤ)
    have hc_dvd : (q : ℤ) ∣ c := by
      apply int_dvd_of_zmod_eq_zero hq1
      have hc_z : (c : ZMod q) = finToZMod hq1 (psiSeq hq1 x d₂) -
          finToZMod hq1 (psiSeq hq1 y d₂_pred) - finToZMod hq1 (psiSeq hq1 y d₂) := by
        dsimp only [c, finToZMod]; push_cast; ring
      rw [hc_z]
      have hd2p_lt : d₂_pred.val + 1 < m + 1 := by dsimp [d₂_pred]; have := d₂.isLt; omega
      rw [finToZMod_psiSeq, finToZMod_psiSeq, finToZMod_psiSeq]
      simp only [hd2p_lt, ↓reduceDIte]
      have hd2p_succ : (⟨d₂_pred.val + 1, hd2p_lt⟩ : Fin (m + 1)) = d₂ :=
        Fin.ext (by dsimp [d₂_pred]; have : d₁.val < d₂.val := hd_lt; omega)
      have hmid_last : x d₂ = y d₂_pred := by
        have := hxy_mid ⟨d₂.val - 1, by have := d₂.isLt; omega⟩
          (by dsimp; have : d₁.val < d₂.val := hd_lt; omega)
          (by dsimp; have : d₁.val < d₂.val := hd_lt; omega)
        have hs : (⟨d₂.val - 1, by have := d₂.isLt; omega⟩ : Fin m).succ = d₂ :=
          Fin.ext (by simp; have : d₁.val < d₂.val := hd_lt; omega)
        have hc' : (⟨d₂.val - 1, by have := d₂.isLt; omega⟩ : Fin m).castSucc = d₂_pred := rfl
        rwa [hs, hc'] at this
      rw [hd2p_succ, hmid_last]
      by_cases hlt : d₂.val + 1 < m + 1
      · simp only [hlt, ↓reduceDIte]
        rw [hxy_gt ⟨d₂.val + 1, hlt⟩ (by dsimp; omega)]
        ring
      · simp only [hlt, ↓reduceDIte]
        ring
    have hc_cases : c = 0 ∨ c = -(q : ℤ) := by
      have h1 := (psiSeq hq1 x d₂).isLt
      have h2 := (psiSeq hq1 y d₂_pred).isLt
      have h3 := (psiSeq hq1 y d₂).isLt
      obtain ⟨t, ht⟩ := hc_dvd
      have ht_bounds : -2 < t ∧ t < 1 := by
        constructor
        · by_contra hle; have hle' : t ≤ -2 := by omega
          nlinarith [show (q : ℤ) ≥ 2 by omega]
        · by_contra hge; have hge' : 1 ≤ t := by omega
          nlinarith [show (q : ℤ) ≥ 2 by omega]
      have ht_cases : t = 0 ∨ t = -1 := by omega
      rcases ht_cases with rfl | rfl
      · left; omega
      · right; omega
    let u := psiTailDiff hq1 x y
    have hu_succ : ∀ k : Fin (m + 1), (hk : k.val + 1 < m + 1) →
        u k = ((psiSeq hq1 x k).val : ℤ) - ((psiSeq hq1 y k).val : ℤ) + u ⟨k.val + 1, hk⟩ := by
      intro k hk
      let k' : Fin (m + 1) := ⟨k.val + 1, hk⟩
      have hk_lt : k < k' := Fin.lt_def.mpr (by simp [k'])
      have hsub : u k - u k' = ((psiSeq hq1 x k).val : ℤ) - ((psiSeq hq1 y k).val : ℤ) := by
        dsimp only [u]
        rw [psiTailDiff, psiTailDiff, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · simp [not_le_of_gt hk_lt]
        · intro ℓ _ hℓk
          have hiff : k ≤ ℓ ↔ k' ≤ ℓ := by
            rw [Fin.le_def, Fin.le_def]; dsimp [k']; omega
          by_cases hle : k ≤ ℓ
          · rw [ite_eq_left hle, ite_eq_left (hiff.mp hle), sub_self]
          · rw [ite_eq_right hle, ite_eq_right (fun h ↦ hle (hiff.mpr h)), sub_self]
        · intro hmem; exact absurd (Finset.mem_univ k) hmem
      linarith
    have hu_gt : ∀ k : Fin (m + 1), d₂ < k → u k = 0 := fun k hk ↦ by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hki
      · rw [hpsi_gt i (hk.trans_le hki), sub_self]
      · rfl
    have hu_d2 : u d₂ = c + ((psiSeq hq1 y d₂_pred).val : ℤ) := by
      by_cases hlt : d₂.val + 1 < m + 1
      · rw [hu_succ d₂ hlt, hu_gt ⟨d₂.val + 1, hlt⟩ (Fin.lt_def.mpr (by simp)), add_zero]
        dsimp only [c]; ring
      · have hd2_last : ∀ i : Fin (m + 1), d₂ ≤ i → i = d₂ := fun i hi ↦
          le_antisymm (Fin.le_def.mpr (by have := i.isLt; omega)) hi
        dsimp only [u]
        rw [psiTailDiff, Finset.sum_eq_single d₂]
        · simp only [le_refl, ↓reduceIte]; dsimp only [c]; ring
        · intro i _ hid2
          simp [show ¬ d₂ ≤ i from fun h ↦ hid2 (hd2_last i h)]
        · intro hmem; exact absurd (Finset.mem_univ d₂) hmem
    have hu_mid : ∀ k : Fin (m + 1), d₁ ≤ k → k < d₂ →
        u k = ((psiSeq hq1 x k).val : ℤ) + c := by
      suffices hdown : ∀ d : ℕ, ∀ k : Fin (m + 1), d₂.val - k.val = d → d₁ ≤ k → k < d₂ →
          u k = ((psiSeq hq1 x k).val : ℤ) + c from
        fun k hk1 hk2 ↦ hdown (d₂.val - k.val) k rfl hk1 hk2
      intro d
      induction d with
      | zero => intro k hk _ hk2; exfalso; exact absurd hk2 (not_lt.mpr (Fin.le_def.mpr (by omega)))
      | succ d ih =>
        intro k hk hd1k hkd2
        have hlt : k.val + 1 < m + 1 := by have := d₂.isLt; have : k.val < d₂.val := hkd2; omega
        rw [hu_succ k hlt]
        rcases eq_or_lt_of_le (show k.val + 1 ≤ d₂.val from hkd2) with hnext | hnext
        · have hk_pred : k = d₂_pred := Fin.ext (by dsimp [d₂_pred]; omega)
          have hnext_fin : (⟨k.val + 1, hlt⟩ : Fin (m + 1)) = d₂ := Fin.ext hnext
          rw [hnext_fin, hu_d2, hk_pred]
          ring
        · have h1 : d₂.val - (⟨k.val + 1, hlt⟩ : Fin (m + 1)).val = d := by dsimp; omega
          have h2 : d₁ ≤ ⟨k.val + 1, hlt⟩ := hd1k.trans (Fin.le_def.mpr (by simp))
          have h3 : (⟨k.val + 1, hlt⟩ : Fin (m + 1)) < d₂ := Fin.lt_def.mpr hnext
          rw [ih ⟨k.val + 1, hlt⟩ h1 h2 h3, hpsi_mid k hd1k hnext]
          ring
    have hu_lt : ∀ k : Fin (m + 1), k < d₁ →
        u k = ((psiSeq hq1 x ⟨d₁.val - 1, by have := d₁.isLt; omega⟩).val : ℤ) -
          ((psiSeq hq1 y ⟨d₁.val - 1, by have := d₁.isLt; omega⟩).val : ℤ) +
            ((psiSeq hq1 x d₁).val : ℤ) + c := by
      intro k hk
      let d₁_pred : Fin (m + 1) := ⟨d₁.val - 1, by have := d₁.isLt; omega⟩
      have hu_d1_pred : u d₁_pred = ((psiSeq hq1 x d₁_pred).val : ℤ) -
          ((psiSeq hq1 y d₁_pred).val : ℤ) + ((psiSeq hq1 x d₁).val : ℤ) + c := by
        have hlt : d₁_pred.val + 1 < m + 1 := by dsimp [d₁_pred]; have := d₁.isLt; omega
        have hnext : (⟨d₁_pred.val + 1, hlt⟩ : Fin (m + 1)) = d₁ :=
          Fin.ext (by dsimp [d₁_pred]; have : k.val < d₁.val := hk; omega)
        rw [hu_succ d₁_pred hlt, hnext, hu_mid d₁ le_rfl hd_lt]
        ring
      suffices hdown : ∀ d : ℕ, ∀ j : Fin (m + 1), d₁.val - 1 - j.val = d → j < d₁ →
          u j = u d₁_pred from
        (hdown (d₁.val - 1 - k.val) k rfl hk).trans hu_d1_pred
      intro d
      induction d with
      | zero =>
        intro j hj hj1
        have heq : j = d₁_pred := Fin.ext (by dsimp [d₁_pred]; have : j.val < d₁.val := hj1; omega)
        rw [heq]
      | succ d ih =>
        intro j hj hj1
        have hlt : j.val + 1 < m + 1 := by have := d₁.isLt; have : j.val < d₁.val := hj1; omega
        have hj1_lt : j.val + 1 < d₁.val := by have : j.val < d₁.val := hj1; omega
        rw [hu_succ j hlt, hpsi_lt j hj1_lt, sub_self, zero_add]
        exact ih ⟨j.val + 1, hlt⟩ (by dsimp; omega) (Fin.lt_def.mpr hj1_lt)
    have hlt_b_cases : ∀ (h0 : 0 < d₁.val),
        let d₁_pred : Fin (m + 1) := ⟨d₁.val - 1, by have := d₁.isLt; omega⟩
        let b : ℤ := ((psiSeq hq1 x d₁_pred).val : ℤ) - ((psiSeq hq1 y d₁_pred).val : ℤ) +
          ((psiSeq hq1 x d₁).val : ℤ)
        b = 0 ∨ b = (q : ℤ) := by
      intro h0 d₁_pred b
      have hb_dvd : (q : ℤ) ∣ b := by
        apply int_dvd_of_zmod_eq_zero hq1
        have hb_z : (b : ZMod q) = finToZMod hq1 (psiSeq hq1 x d₁_pred) -
            finToZMod hq1 (psiSeq hq1 y d₁_pred) + finToZMod hq1 (psiSeq hq1 x d₁) := by
          dsimp only [b, finToZMod]; push_cast; ring
        rw [hb_z]
        have hd1p_lt : d₁_pred.val + 1 < m + 1 := by dsimp [d₁_pred]; have := d₁.isLt; omega
        have hd1_lt_m : d₁.val + 1 < m + 1 := by
          have := d₂.isLt; have : d₁.val < d₂.val := hd_lt; omega
        rw [finToZMod_psiSeq, finToZMod_psiSeq, finToZMod_psiSeq]
        simp only [hd1p_lt, hd1_lt_m, ↓reduceDIte]
        have hd1p_succ : (⟨d₁_pred.val + 1, hd1p_lt⟩ : Fin (m + 1)) = d₁ :=
          Fin.ext (by dsimp [d₁_pred]; omega)
        rw [hd1p_succ, hxy_lt d₁_pred (by dsimp [d₁_pred]; omega)]
        have hmid1 : x ⟨d₁.val + 1, hd1_lt_m⟩ = y d₁ :=
          hxy_mid ⟨d₁.val, by have := d₂.isLt; have : d₁.val < d₂.val := hd_lt; omega⟩
            le_rfl (by dsimp; exact hd_lt)
        rw [hmid1]
        ring
      have h1 := (psiSeq hq1 x d₁_pred).isLt
      have h2 := (psiSeq hq1 y d₁_pred).isLt
      have h3 := (psiSeq hq1 x d₁).isLt
      obtain ⟨t, ht⟩ := hb_dvd
      have ht_bounds : -1 < t ∧ t < 2 := by
        constructor
        · by_contra hle; have hle' : t ≤ -1 := by omega
          nlinarith [show (q : ℤ) ≥ 2 by omega]
        · by_contra hge; have hge' : 2 ≤ t := by omega
          nlinarith [show (q : ℤ) ≥ 2 by omega]
      have ht_cases : t = 0 ∨ t = 1 := by omega
      rcases ht_cases with rfl | rfl <;> [left; right] <;> omega
    have hsign_and_bound :
        ((∀ k : Fin (m + 1), 0 ≤ u k) ∨ (∀ k : Fin (m + 1), u k ≤ 0)) ∧
        |u d₂| ≤ (q : ℤ) - 1 ∧ ∀ k : Fin (m + 1), |u k| ≤ (q : ℤ) := by
      rcases hc_cases with hc0 | hcq
      · refine ⟨Or.inl fun k ↦ ?_, ?_, fun k ↦ ?_⟩
        · rcases lt_trichotomy k d₁ with hkd1 | hkd1_eq | hd1k
          · rw [hu_lt k hkd1, hc0, add_zero]
            rcases hlt_b_cases (by have : k.val < d₁.val := hkd1; omega) with hb | hb <;> omega
          · rw [hkd1_eq, hu_mid d₁ le_rfl hd_lt, hc0]; omega
          · rcases lt_trichotomy k d₂ with hkd2 | hkd2_eq | hd2k
            · rw [hu_mid k hd1k.le hkd2, hc0]; omega
            · rw [hkd2_eq, hu_d2, hc0]; omega
            · rw [hu_gt k hd2k]
        · rw [hu_d2, hc0, zero_add, abs_of_nonneg (Int.natCast_nonneg _)]
          have := (psiSeq hq1 y d₂_pred).isLt; omega
        · rcases lt_trichotomy k d₁ with hkd1 | hkd1_eq | hd1k
          · rw [hu_lt k hkd1, hc0, add_zero]
            rcases hlt_b_cases (by have : k.val < d₁.val := hkd1; omega) with hb | hb <;>
              simp [hb, abs_of_nonneg]
          · rw [hkd1_eq, hu_mid d₁ le_rfl hd_lt, hc0, add_zero,
              abs_of_nonneg (Int.natCast_nonneg _)]
            have := (psiSeq hq1 x d₁).isLt; omega
          · rcases lt_trichotomy k d₂ with hkd2 | hkd2_eq | hd2k
            · rw [hu_mid k hd1k.le hkd2, hc0, add_zero, abs_of_nonneg (Int.natCast_nonneg _)]
              have := (psiSeq hq1 x k).isLt; omega
            · rw [hkd2_eq, hu_d2, hc0, zero_add, abs_of_nonneg (Int.natCast_nonneg _)]
              have := (psiSeq hq1 y d₂_pred).isLt; omega
            · rw [hu_gt k hd2k]; norm_num
      · refine ⟨Or.inr fun k ↦ ?_, ?_, fun k ↦ ?_⟩
        · rcases lt_trichotomy k d₁ with hkd1 | hkd1_eq | hd1k
          · rw [hu_lt k hkd1, hcq]
            rcases hlt_b_cases (by have : k.val < d₁.val := hkd1; omega) with hb | hb <;> omega
          · rw [hkd1_eq, hu_mid d₁ le_rfl hd_lt, hcq]
            have := (psiSeq hq1 x d₁).isLt; omega
          · rcases lt_trichotomy k d₂ with hkd2 | hkd2_eq | hd2k
            · rw [hu_mid k hd1k.le hkd2, hcq]
              have := (psiSeq hq1 x k).isLt; omega
            · rw [hkd2_eq, hu_d2, hcq]
              have := (psiSeq hq1 y d₂_pred).isLt; omega
            · rw [hu_gt k hd2k]
        · have hy_pos : 1 ≤ (psiSeq hq1 y d₂_pred).val := by
            have := (psiSeq hq1 x d₂).isLt; have := (psiSeq hq1 y d₂).isLt
            dsimp only [c] at hcq; omega
          rw [hu_d2, hcq, abs_le]
          have := (psiSeq hq1 y d₂_pred).isLt; omega
        · rcases lt_trichotomy k d₁ with hkd1 | hkd1_eq | hd1k
          · rw [hu_lt k hkd1, hcq]
            rcases hlt_b_cases (by have : k.val < d₁.val := hkd1; omega) with hb | hb
            · rw [hb, zero_add, abs_neg, abs_of_nonneg (by omega)]
            · rw [hb, add_neg_cancel, abs_zero]; omega
          · rw [hkd1_eq, hu_mid d₁ le_rfl hd_lt, hcq, abs_le]
            have := (psiSeq hq1 x d₁).isLt; omega
          · rcases lt_trichotomy k d₂ with hkd2 | hkd2_eq | hd2k
            · rw [hu_mid k hd1k.le hkd2, hcq, abs_le]
              have := (psiSeq hq1 x k).isLt; omega
            · rw [hkd2_eq, hu_d2, hcq, abs_le]
              have := (psiSeq hq1 y d₂_pred).isLt; omega
            · rw [hu_gt k hd2k]; norm_num
    rcases hsign_and_bound with ⟨hsign, hud2, hbound⟩
    have hsum_abs : |∑ k : Fin (m + 1), u k| < (q * (m + 1) : ℤ) := by
      have htri : |∑ k : Fin (m + 1), u k| ≤ ∑ k : Fin (m + 1), |u k| :=
        Finset.abs_sum_le_sum_abs _ _
      have hsplit : ∑ k : Fin (m + 1), |u k| = |u d₂| + ∑ k ∈ Finset.univ.erase d₂, |u k| :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ d₂)).symm
      have hrest : ∑ k ∈ Finset.univ.erase d₂, |u k| ≤ (m : ℤ) * (q : ℤ) := by
        calc ∑ k ∈ Finset.univ.erase d₂, |u k|
            ≤ ∑ _k ∈ Finset.univ.erase d₂, (q : ℤ) :=
              Finset.sum_le_sum fun k _ ↦ hbound k
          _ = (Finset.univ.erase d₂).card * (q : ℤ) := by simp
          _ = (m : ℤ) * (q : ℤ) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ d₂), Finset.card_univ, Fintype.card_fin]
              simp
      have hcalc : (q : ℤ) - 1 + (m : ℤ) * (q : ℤ) = (q : ℤ) * ((m : ℤ) + 1) - 1 := by ring
      linarith [htri, hsplit, hud2, hrest, hcalc]
    have hsum_dvd : (q * (m + 1) : ℤ) ∣ ∑ k : Fin (m + 1), u k := by
      rw [← finVT_psiSeq_sub_eq hq1 x y]
      exact_mod_cast hdvd_vt
    have hsum_zero : ∑ k : Fin (m + 1), u k = 0 := by
      obtain ⟨k, hk⟩ := hsum_dvd
      rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (q * (m + 1) : ℤ))] at hsum_abs
      have hk0 : k = 0 := by
        by_contra hk_ne
        have hmul : (q * (m + 1) : ℤ) * 1 ≤ (q * (m + 1) : ℤ) * |k| :=
          Int.mul_le_mul_of_nonneg_left (Int.one_le_abs hk_ne) (by positivity)
        linarith
      simp [hk, hk0]
    have hu_zero : ∀ k : Fin (m + 1), u k = 0 := by
      rcases hsign with hpos | hneg
      · exact fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hpos j)).mp hsum_zero k
          (Finset.mem_univ k)
      · have hsum_neg : (∑ k : Fin (m + 1), -u k) = 0 := by
          rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
        intro k
        have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ neg_nonneg.mpr (hneg j))).mp
          hsum_neg k (Finset.mem_univ k)
        omega
    exact eq_of_psiTailDiff_eq_zero hq1 hu_zero

/-- **Unlabelled Lemma** (`Tuan2024IT` Theorem 3, uniqueness): for $q, n \ge 2$ (in fact $n \ge 1$),
given $\mathrm{vt}(\psi(\mathbf{x})) \pmod{qn}$, $\mathbf{x} \in \Sigma_q^n$ is uniquely determined
by any single-deletion subsequence $\mathbf{y} \in \mathcal{D}_1(\mathbf{x})$. -/
theorem psi_vt_single_deletion_unique {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    {x y : Fin n → Fin q}
    (hvt : (finVT (psiSeq (by omega) x) : ZMod (q * n)) =
      (finVT (psiSeq (by omega) y) : ZMod (q * n)))
    {d₁ d₂ : Fin n} (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt y d₂) :
    x = y := by
  rcases le_total d₁ d₂ with hd | hd
  · exact psi_vt_single_deletion_unique_le hq hn hvt hd hdel
  · exact (psi_vt_single_deletion_unique_le hq hn hvt.symm hd hdel.symm).symm

/-- Computable single-deletion decoder for `q`-ary sequences via `vt(ψ(x)) mod (q * n)`. -/
def psiVTDecodeMod (q n : ℕ) (hq : 1 ≤ q) (a : ZMod (q * n)) (y : Fin (n - 1) → Fin q) :
    Fin n → Fin q :=
  if hn : 0 < n then
    let p : Fin (n * q) → Prop := fun idx ↦
      let d : Fin n :=
        ⟨idx.val / q, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm n q))⟩
      let b : Fin q := ⟨idx.val % q, Nat.mod_lt _ (by omega)⟩
      (finVT (psiSeq hq (insertAt y d b)) : ZMod (q * n)) = a
    if h : ∃ idx : Fin (n * q), p idx then
      let idx := Fin.find p h
      let d : Fin n :=
        ⟨idx.val / q, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm n q))⟩
      let b : Fin q := ⟨idx.val % q, Nat.mod_lt _ (by omega)⟩
      insertAt y d b
    else fun _ ↦ ⟨0, hq⟩
  else
    fun i ↦ Fin.elim0 ((Nat.eq_zero_of_not_pos hn) ▸ i)

/-- **Unlabelled Lemma** (`Tuan2024IT` Theorem 3, decoding): for $q \ge 2$ and $n \ge 1$,
`psiVTDecodeMod` recovers $\mathbf{x}$ from $\mathrm{vt}(\psi(\mathbf{x})) \pmod{qn}$ and any
single-deletion descendant $\mathbf{y} = \mathrm{deleteAt}\, \mathbf{x}\, d$. -/
theorem psiVTDecodeMod_eq {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    {x : Fin n → Fin q} {a : ZMod (q * n)} (ha : (finVT (psiSeq (by omega) x) : ZMod (q * n)) = a)
    {d : Fin n} {y : Fin (n - 1) → Fin q} (hy : TauCeti.deleteAt x d = y) :
    psiVTDecodeMod q n (by omega) a y = x := by
  have hn0 : 0 < n := by omega
  let idx₀ : Fin (n * q) := ⟨(x d).val + d.val * q, by
    have := d.isLt; have := (x d).isLt; nlinarith⟩
  have hmatch₀ :
      (finVT (psiSeq (by omega) (insertAt y
        ⟨idx₀.val / q, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (Nat.mul_comm n q))⟩
        ⟨idx₀.val % q, Nat.mod_lt _ (by omega)⟩)) : ZMod (q * n)) = a := by
    have hd_eq :
        (⟨idx₀.val / q, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx₀.isLt (Nat.mul_comm n q))⟩ :
          Fin n) = d := Fin.ext (by
      dsimp only [idx₀]
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (x d).isLt, zero_add])
    have hb_eq : (⟨idx₀.val % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = x d := Fin.ext (by
      dsimp only [idx₀]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (x d).isLt])
    rw [hd_eq, hb_eq, ← hy, insertAt_deleteAt, ha]
  dsimp only [psiVTDecodeMod]
  rw [dite_eq_left hn0, dite_eq_left ⟨idx₀, hmatch₀⟩]
  have hspec := Fin.find_spec (p := fun idx : Fin (n * q) ↦
    let d' : Fin n :=
      ⟨idx.val / q, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm n q))⟩
    let b' : Fin q := ⟨idx.val % q, Nat.mod_lt _ (by omega)⟩
    (finVT (psiSeq (by omega) (insertAt y d' b')) : ZMod (q * n)) = a) ⟨idx₀, hmatch₀⟩
  dsimp only at hspec
  exact psi_vt_single_deletion_unique hq hn (hspec.trans ha.symm)
    ((deleteAt_insertAt y _ _).trans hy.symm)

end DifferentialVT

/-! ### 2. `q`-ary `1`-CDCC (Theorem 5.4) -/

section Theorem54

/-- $q$-ary $1$-CDCC $\mathcal{C}_{q,1}^D(a) = \{\mathbf{c} \in \Phi_{q,k}^n :
\sum_{i=0}^{k-1} \mathrm{vt}(\psi(\mathbf{c}_i)) \equiv a \pmod{qn}\}$. -/
def codeQOneCDCC (q k n a : ℕ) (hq : 1 ≤ q) : Finset (OrderedSeq q k n) :=
  Finset.univ.filter fun c ↦
    (((∑ i : Fin k, finVT (psiSeq hq (seqRow c i)) : ℕ) : ZMod (q * n))) = a

@[simp]
theorem mem_codeQOneCDCC_iff {q k n a : ℕ} (hq : 1 ≤ q) {c : OrderedSeq q k n} :
    c ∈ codeQOneCDCC q k n a hq ↔
      (((∑ i : Fin k, finVT (psiSeq hq (seqRow c i)) : ℕ) : ZMod (q * n))) =
        (a : ZMod (q * n)) := by
  simp only [codeQOneCDCC, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma eq_of_codeQOneCDCC_common_output {q k n a : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    {c₁ c₂ : OrderedSeq q k n}
    (hc₁ : c₁ ∈ codeQOneCDCC q k n a (by omega)) (hc₂ : c₂ ∈ codeQOneCDCC q k n a (by omega))
    {y : Fin k → List (Fin q)}
    (hy₁ : ∀ i : Fin k, List.Sublist (y i) (List.ofFn (seqRow c₁ i)) ∧
      ((y i).length = n ∨ (y i).length = n - 1))
    (hy₂ : ∀ i : Fin k, List.Sublist (y i) (List.ofFn (seqRow c₂ i)) ∧
      ((y i).length = n ∨ (y i).length = n - 1))
    (hcard : (Finset.univ.filter fun i : Fin k ↦ (y i).length < n).card ≤ 1) :
    c₁ = c₂ := by
  classical
  let S := Finset.univ.filter fun i : Fin k ↦ (y i).length < n
  have h_undel : ∀ i ∉ S, seqRow c₁ i = seqRow c₂ i := fun i hi ↦
    undeleted_rows_eq_of_sublist (fun j ↦ (hy₁ j).1) (fun j ↦ (hy₂ j).1)
      (not_lt.mp fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
    exact OrderedSeq.ext_rows fun i ↦
      h_undel i (by rw [hS0]; exact Finset.notMem_empty i)
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have hi₀_S : i₀ ∈ S := by dsimp only [S]; rw [hi₀]; exact Finset.mem_singleton_self i₀
    have hlen : (y i₀).length = n - 1 := by
      have hlt : (y i₀).length < n := (Finset.mem_filter.mp hi₀_S).2
      rcases (hy₁ i₀).2 with heq | hsub <;> [omega; exact hsub]
    obtain ⟨d₁, hd₁⟩ := sublist_ofFn_length_sub_one hn (hy₁ i₀).1 hlen
    obtain ⟨d₂, hd₂⟩ := sublist_ofFn_length_sub_one hn (hy₂ i₀).1 hlen
    have hsum_eq :
        (((∑ i : Fin k, finVT (psiSeq (by omega) (seqRow c₁ i)) : ℕ) : ZMod (q * n))) =
          (((∑ i : Fin k, finVT (psiSeq (by omega) (seqRow c₂ i)) : ℕ) : ZMod (q * n))) :=
      (mem_codeQOneCDCC_iff (by omega)).mp hc₁ |>.trans
        ((mem_codeQOneCDCC_iff (by omega)).mp hc₂).symm
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀, (finVT (psiSeq (by omega) (seqRow c₁ i)) : ZMod (q * n)) =
          ∑ i ∈ Finset.univ.erase i₀, (finVT (psiSeq (by omega) (seqRow c₂ i)) : ZMod (q * n)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [h_undel i (by dsimp only [S]; rw [hi₀, Finset.mem_singleton]
                          exact Finset.ne_of_mem_erase hi)]
    have hvt_i0 : (finVT (psiSeq (by omega) (seqRow c₁ i₀)) : ZMod (q * n)) =
        (finVT (psiSeq (by omega) (seqRow c₂ i₀)) : ZMod (q * n)) := by
      push_cast at hsum_eq
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hrest] at hsum_eq
      exact add_right_cancel hsum_eq
    have hrow_i0 := psi_vt_single_deletion_unique hq hn hvt_i0
      (eq_of_listOfFn_eq (hd₁.symm.trans hd₂))
    refine OrderedSeq.ext_rows fun i ↦ ?_
    by_cases hi : i = i₀
    · subst hi; exact hrow_i0
    · exact h_undel i (by dsimp only [S]; rw [hi₀, Finset.mem_singleton]; exact hi)

/-- **Theorem 5.4** (`thm_q1cdcc`, total-deletion characterization): for $q \ge 2$ and $n \ge 1$
(hence $q, n \ge 3$), `codeQOneCDCC q k n a` is a $1$-CDCC. -/
theorem isTotalDelCDCC_codeQOneCDCC {q k n a : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    IsTotalDelCDCC 1 (codeQOneCDCC q k n a (by omega)) := by
  classical
  intro c₁ hc₁ c₂ hc₂ d₁ d₂ hd₁ hd₂ hn₁ hn₂ y hy₁ hy₂
  have hle1 : ∀ i : Fin k, d₁ i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d₁ j)) (Finset.mem_univ i)).trans hd₁.le
  have h_y_len : ∀ i : Fin k, (y i).length = n ∨ (y i).length = n - 1 := fun i ↦ by
    have h1 := (hy₁ i).1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle1 i) with h0 | h1' <;> [left; right] <;> omega
  have hcard : (Finset.univ.filter fun i : Fin k ↦ (y i).length < n).card ≤ 1 := by
    have hsum_le :
        (Finset.univ.filter fun i : Fin k ↦ (y i).length < n).card ≤ ∑ i : Fin k, d₁ i := by
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hlt
      · have := (hy₁ i).1; omega
      · exact Nat.zero_le _
    omega
  exact eq_of_codeQOneCDCC_common_output hq hn hc₁ hc₂
    (fun i ↦ ⟨(hy₁ i).2, h_y_len i⟩) (fun i ↦ ⟨(hy₂ i).2, h_y_len i⟩) hcard

/-- **Theorem 5.4** (`thm_q1cdcc`, $t$-channel characterization): `codeQOneCDCC q k n a` is also a
$1$-$(1)$-CDCC. -/
theorem isTChannelDelCDCC_codeQOneCDCC {q k n a : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    IsTChannelDelCDCC (fun _ : Fin 1 ↦ 1) (codeQOneCDCC q k n a (by omega)) := by
  rw [isTChannelDelCDCC_ones_iff hn]
  intro c₁ hc₁ c₂ hc₂ y ⟨hcard, hy₁⟩ ⟨_, hy₂⟩
  exact eq_of_codeQOneCDCC_common_output hq hn hc₁ hc₂ hy₁ hy₂ hcard

/-- **Theorem 5.4** (`thm_q1cdcc`, redundancy bound): there exists $0 \le a < q n$ such that
`codeQOneCDCC q k n a` has redundancy at most $\log_{Q_{q,k}}(q n)$. -/
theorem exists_codeQOneCDCC_redundancy_le {q k n : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ a : ℕ, a < q * n ∧ IsTotalDelCDCC 1 (codeQOneCDCC q k n a (by omega)) ∧
      0 < (codeQOneCDCC q k n a (by omega)).card ∧
      codeRedundancy q k n (codeQOneCDCC q k n a (by omega)) ≤
        Real.logb (alphabetSize q k : ℝ) ((q * n : ℕ) : ℝ) := by
  have hqn_pos : 0 < q * n := Nat.mul_pos (by omega) (by omega)
  have : NeZero (q * n) := ⟨hqn_pos.ne'⟩
  let f : OrderedSeq q k n → ZMod (q * n) :=
    fun c ↦ (((∑ i : Fin k, finVT (psiSeq (by omega) (seqRow c i)) : ℕ) : ZMod (q * n)))
  obtain ⟨aZ, hpos, hred⟩ := exists_codeRedundancy_le_of_partition hq hk f
  have hCeq : codeQOneCDCC q k n aZ.val (by omega) =
      Finset.univ.filter fun c : OrderedSeq q k n ↦ f c = aZ := by
    ext c; simp [mem_codeQOneCDCC_iff, f]
  refine ⟨aZ.val, ZMod.val_lt aZ, isTotalDelCDCC_codeQOneCDCC hq hn, ?_, ?_⟩
  · rwa [hCeq]
  · rw [hCeq]; simpa [ZMod.card] using hred

end Theorem54

/-! ### 3. Marker-based `q`-ary `1`-CDCC $\mathcal{C}_3^D$ (Unlabelled Theorem, `ll. 1234–1249`) -/

section UnlabelledPhi3D

theorem two_le_alphabetSize {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : 2 ≤ alphabetSize q k := by
  rw [← card_orderedLetter q k (by omega)]
  let x0 := zeroLetter q k (by omega)
  let x1 := oneLetter q k hq
  have hne : x0 ≠ x1 := by
    intro h
    have hv := congrArg (fun σ : OrderedLetter q k ↦ (σ.vec ⟨0, hk⟩).val) h
    simp [x0, x1] at hv
  exact Fintype.one_lt_card_iff.mpr ⟨x0, x1, hne⟩

/-- Syndrome map $x \mapsto \sum_{i=1}^k \mathrm{vt}(\psi(x_i)) \bmod (q m)$ for `phiThreeD`. -/
def phiThreeDSyn (q k m : ℕ) (hq : 2 ≤ q) (hm : 1 ≤ m) (x : OrderedSeq q k m) (_j : Fin 1) :
    Fin (q * m) :=
  ⟨(∑ i : Fin k, finVT (psiSeq (by omega) (seqRow x i))) % (q * m),
    Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩

/-- Marker-based systematic encoding map $\varphi_3^D : \Phi_{q,k}^m \to \Phi_{q,k}^n$ where
$n = m + 2 + \lceil \log_{Q_{q,k}}(q m) \rceil$. -/
noncomputable def phiThreeD (q k m : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    OrderedSeq q k m → OrderedSeq q k (markerCodeLen (alphabetSize q k) m 1 (q * m)) :=
  markerEncode q k m 1 (q * m) (alphabetSize q k) hq (two_le_alphabetSize hq hk)
    (orderedLetterEquivFin q k (by omega)) (phiThreeDSyn q k m hq hm)

/-- Explicit marker-based systematic $1$-CDCC $\mathcal{C}_3^D = \mathrm{im}(\varphi_3^D)$. -/
noncomputable def codePhiThreeD (q k m : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Finset (OrderedSeq q k (markerCodeLen (alphabetSize q k) m 1 (q * m))) :=
  Finset.univ.image (phiThreeD q k m hq hk hm)

theorem phiThreeD_injective {q k m : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Function.Injective (phiThreeD q k m hq hk hm) :=
  markerEncode_injective hq (two_le_alphabetSize hq hk)
    (orderedLetterEquivFin q k (by omega)) (phiThreeDSyn q k m hq hm)

private lemma eq_of_codePhiThreeD_common_output {q k m : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hm : 1 ≤ m)
    {c₁ c₂ : OrderedSeq q k (markerCodeLen (alphabetSize q k) m 1 (q * m))}
    (hc₁ : c₁ ∈ codePhiThreeD q k m hq hk hm) (hc₂ : c₂ ∈ codePhiThreeD q k m hq hk hm)
    {y : Fin k → List (Fin q)}
    (hy₁ : ∀ i : Fin k, List.Sublist (y i) (List.ofFn (seqRow c₁ i)) ∧
      ((y i).length = markerCodeLen (alphabetSize q k) m 1 (q * m) ∨
        (y i).length = markerCodeLen (alphabetSize q k) m 1 (q * m) - 1))
    (hy₂ : ∀ i : Fin k, List.Sublist (y i) (List.ofFn (seqRow c₂ i)) ∧
      ((y i).length = markerCodeLen (alphabetSize q k) m 1 (q * m) ∨
        (y i).length = markerCodeLen (alphabetSize q k) m 1 (q * m) - 1))
    (hcard : (Finset.univ.filter fun i : Fin k ↦
      (y i).length < markerCodeLen (alphabetSize q k) m 1 (q * m)).card ≤ 1) :
    c₁ = c₂ := by
  classical
  set Q := alphabetSize q k
  set n := markerCodeLen Q m 1 (q * m)
  set Δ := Nat.clog Q (q * m)
  have hQ2 : 2 ≤ Q := two_le_alphabetSize hq hk
  have hn1 : 1 ≤ n := by nlinarith [markerCodeLen_def Q m 1 (q * m), Nat.zero_le Δ]
  have hm_lt_n : m < n := by nlinarith [markerCodeLen_def Q m 1 (q * m), Nat.zero_le Δ]
  rcases Finset.mem_image.mp hc₁ with ⟨x₁, _, rfl⟩
  rcases Finset.mem_image.mp hc₂ with ⟨x₂, _, rfl⟩
  set e := orderedLetterEquivFin q k (by omega)
  let syn := phiThreeDSyn q k m hq hm
  change markerEncode q k m 1 (q * m) Q hq hQ2 e syn x₁ =
    markerEncode q k m 1 (q * m) Q hq hQ2 e syn x₂
  set c₁ := markerEncode q k m 1 (q * m) Q hq hQ2 e syn x₁
  set c₂ := markerEncode q k m 1 (q * m) Q hq hQ2 e syn x₂
  let S := Finset.univ.filter fun i : Fin k ↦ (y i).length < n
  have h_undel : ∀ i ∉ S, seqRow c₁ i = seqRow c₂ i := fun i hi ↦
    undeleted_rows_eq_of_sublist (fun j ↦ (hy₁ j).1) (fun j ↦ (hy₂ j).1)
      (not_lt.mp fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  have h_undel_x : ∀ i ∉ S, seqRow x₁ i = seqRow x₂ i := fun i hi ↦ by
    ext u
    have hcu := congrFun (h_undel i hi) ⟨u.val, by rw [markerCodeLen_def]; omega⟩
    simpa [c₁, c₂, seqRow_apply, markerEncode_lt] using congrArg Fin.val hcu
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
    exact congrArg (markerEncode q k m 1 (q * m) Q hq hQ2 e syn)
      (OrderedSeq.ext_rows fun i ↦ h_undel_x i (by rw [hS0]; exact Finset.notMem_empty i))
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have hi₀_S : i₀ ∈ S := by dsimp only [S]; rw [hi₀]; exact Finset.mem_singleton_self i₀
    have hlen : (y i₀).length = n - 1 := by
      have hlt : (y i₀).length < n := (Finset.mem_filter.mp hi₀_S).2
      rcases (hy₁ i₀).2 with heq | hsub
      · exfalso
        have heq' : (y i₀).length = n := heq
        omega
      · exact hsub
    obtain ⟨d₁, hd₁⟩ := sublist_ofFn_length_sub_one hn1 (hy₁ i₀).1 hlen
    obtain ⟨d₂, hd₂⟩ := sublist_ofFn_length_sub_one hn1 (hy₂ i₀).1 hlen
    have hd_spec : TauCeti.deleteAt (seqRow c₁ i₀) d₁ = TauCeti.deleteAt (seqRow c₂ i₀) d₂ :=
      eq_of_listOfFn_eq (hd₁.symm.trans hd₂)
    have hprobe : d₁.val ≤ m ↔ d₂.val ≤ m := by
      have hp1 := (markerProbe_iff hq hQ2 e syn x₁ i₀ d₁ 0).1
      have hp2 := (markerProbe_iff hq hQ2 e syn x₂ i₀ d₂ 0).1
      have heq := congrFun hd_spec ⟨m + (0 : Fin 1).val * (Nat.clog Q (q * m) + 2),
        markerProbe_lt (Q := Q) (m := m) (t := 1) (p := q * m) (j := (0 : Fin 1)) (by omega)⟩
      dsimp only [c₁, c₂] at heq
      dsimp only at hp1 hp2
      simp only [Fin.val_zero, zero_mul, add_zero] at hp1 hp2 heq
      exact hp1.symm.trans (by rw [heq]; exact hp2)
    have hrow_i0 : seqRow x₁ i₀ = seqRow x₂ i₀ := by
      by_cases hd1 : d₁.val ≤ m
      · have hd2 : d₂.val ≤ m := hprobe.mp hd1
        have hcol_eq : ∀ r : Fin Δ,
            c₁ ⟨m + 2 + r.val, by have := r.isLt; rw [markerCodeLen_def]; omega⟩ =
            c₂ ⟨m + 2 + r.val, by have := r.isLt; rw [markerCodeLen_def]; omega⟩ := by
          intro r
          refine OrderedLetter.ext (funext fun i ↦ ?_)
          let col : Fin n := ⟨m + 2 + r.val, by
            have := r.isLt; dsimp only [n]; rw [markerCodeLen_def]; omega⟩
          change seqRow c₁ i col = seqRow c₂ i col
          by_cases hi : i = i₀
          · subst hi
            let pos : Fin (n - 1) := ⟨m + 1 + r.val, by
              have := r.isLt; dsimp only [n]; rw [markerCodeLen_def]; omega⟩
            have heq := congrFun hd_spec pos
            have hidx1 : Fin.deleteIdx d₁ pos = col :=
              Fin.ext (by
                rw [Fin.deleteIdx_of_ge (by dsimp [pos]; omega)]; dsimp [pos, col]; omega)
            have hidx2 : Fin.deleteIdx d₂ pos = col :=
              Fin.ext (by
                rw [Fin.deleteIdx_of_ge (by dsimp [pos]; omega)]; dsimp [pos, col]; omega)
            rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, hidx1, hidx2] at heq
            exact heq
          · exact congrFun (h_undel i (by
              dsimp only [S]; rw [hi₀, Finset.mem_singleton]; exact hi)) col
        have hexp : expanSeq Q Δ (by omega) (syn x₁ 0).val =
            expanSeq Q Δ (by omega) (syn x₂ 0).val := by
          ext r
          have hcr := hcol_eq r
          dsimp only [c₁, c₂] at hcr
          have h1 := markerEncode_parity hq hQ2 e syn x₁ 0 r
          have h2 := markerEncode_parity hq hQ2 e syn x₂ 0 r
          simp only [Fin.val_zero, zero_mul, add_zero] at h1 h2
          rw [h1, h2] at hcr
          exact congrArg Fin.val (e.symm.injective hcr)
        have hqn_lt := Nat.le_pow_clog (by omega : 1 < Q) (q * m)
        have hsyn_val : (syn x₁ 0).val = (syn x₂ 0).val :=
          expanSeq_injOn (by omega)
            (lt_of_lt_of_le (syn x₁ 0).isLt hqn_lt) (lt_of_lt_of_le (syn x₂ 0).isLt hqn_lt) hexp
        have hsum_eq :
            (((∑ i : Fin k, finVT (psiSeq (by omega) (seqRow x₁ i)) : ℕ) : ZMod (q * m))) =
              (((∑ i : Fin k, finVT (psiSeq (by omega) (seqRow x₂ i)) : ℕ) : ZMod (q * m))) := by
          have : NeZero (q * m) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hsyn_val
        have hrest :
            ∑ i ∈ Finset.univ.erase i₀,
              (finVT (psiSeq (by omega) (seqRow x₁ i)) : ZMod (q * m)) =
            ∑ i ∈ Finset.univ.erase i₀,
              (finVT (psiSeq (by omega) (seqRow x₂ i)) : ZMod (q * m)) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [h_undel_x i (by
              dsimp only [S]
              rw [hi₀, Finset.mem_singleton]
              exact Finset.ne_of_mem_erase hi)]
        have hvt_i0 : (finVT (psiSeq (by omega) (seqRow x₁ i₀)) : ZMod (q * m)) =
            (finVT (psiSeq (by omega) (seqRow x₂ i₀)) : ZMod (q * m)) := by
          push_cast at hsum_eq
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hrest] at hsum_eq
          exact add_right_cancel hsum_eq
        let d'₁ : Fin m := ⟨min d₁.val (m - 1), by omega⟩
        let d'₂ : Fin m := ⟨min d₂.val (m - 1), by omega⟩
        have hdel_x :
            TauCeti.deleteAt (seqRow x₁ i₀) d'₁ = TauCeti.deleteAt (seqRow x₂ i₀) d'₂ := by
          funext r
          have h1 := markerFirstSeg_deleteAt hm hq hQ2 e syn x₁ i₀ hd1 r
          have h2 := markerFirstSeg_deleteAt hm hq hQ2 e syn x₂ i₀ hd2 r
          have heq := congrFun hd_spec ⟨r.val, by have := r.isLt; omega⟩
          exact h1.symm.trans (heq.trans h2)
        exact psi_vt_single_deletion_unique hq hm hvt_i0 hdel_x
      · have hd2 : ¬ d₂.val ≤ m := fun h ↦ hd1 (hprobe.mpr h)
        ext u
        let pos : Fin (n - 1) := ⟨u.val, by have := u.isLt; omega⟩
        have heq := congrFun hd_spec pos
        have h1 : Fin.deleteIdx d₁ pos = ⟨u.val, lt_trans u.isLt hm_lt_n⟩ :=
          Fin.ext (Fin.deleteIdx_of_lt (by dsimp [pos]; have := u.isLt; omega))
        have h2 : Fin.deleteIdx d₂ pos = ⟨u.val, lt_trans u.isLt hm_lt_n⟩ :=
          Fin.ext (Fin.deleteIdx_of_lt (by dsimp [pos]; have := u.isLt; omega))
        rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, h1, h2] at heq
        simpa [c₁, c₂, seqRow_apply, markerEncode_lt] using congrArg Fin.val heq
    have hx_eq : x₁ = x₂ := OrderedSeq.ext_rows fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; exact hrow_i0
      · exact h_undel_x i (by dsimp only [S]; rw [hi₀, Finset.mem_singleton]; exact hi)
    dsimp only [c₁, c₂]
    rw [hx_eq]

/-- **Unlabelled Theorem** (`φ_3^D`, total-deletion characterization): for $q \ge 2$, $k \ge 1$,
and $m \ge 1$ (hence $q, m \ge 3$), `codePhiThreeD q k m` is a $1$-CDCC. -/
theorem isTotalDelCDCC_codePhiThreeD {q k m : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    IsTotalDelCDCC 1 (codePhiThreeD q k m hq hk hm) := by
  classical
  set n := markerCodeLen (alphabetSize q k) m 1 (q * m)
  intro c₁ hc₁ c₂ hc₂ d₁ d₂ hd₁ hd₂ hn₁ hn₂ y hy₁ hy₂
  have hle1 : ∀ i : Fin k, d₁ i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d₁ j)) (Finset.mem_univ i)).trans hd₁.le
  have h_y_len : ∀ i : Fin k, (y i).length = n ∨ (y i).length = n - 1 := fun i ↦ by
    have h1 := (hy₁ i).1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle1 i) with h0 | h1' <;> [left; right] <;> omega
  have hcard : (Finset.univ.filter fun i : Fin k ↦ (y i).length < n).card ≤ 1 := by
    have hsum_le :
        (Finset.univ.filter fun i : Fin k ↦ (y i).length < n).card ≤ ∑ i : Fin k, d₁ i := by
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hlt
      · have := (hy₁ i).1; omega
      · exact Nat.zero_le _
    omega
  exact eq_of_codePhiThreeD_common_output hq hk hm hc₁ hc₂
    (fun i ↦ ⟨(hy₁ i).2, h_y_len i⟩) (fun i ↦ ⟨(hy₂ i).2, h_y_len i⟩) hcard

/-- **Unlabelled Theorem** (`φ_3^D`, $t$-channel characterization): `codePhiThreeD q k m` is also a
$1$-$(1)$-CDCC. -/
theorem isTChannelDelCDCC_codePhiThreeD {q k m : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    IsTChannelDelCDCC (fun _ : Fin 1 ↦ 1) (codePhiThreeD q k m hq hk hm) := by
  have hQ := two_le_alphabetSize hq hk
  have hn1 : 1 ≤ markerCodeLen (alphabetSize q k) m 1 (q * m) := by
    nlinarith [markerCodeLen_def (alphabetSize q k) m 1 (q * m),
      Nat.zero_le (Nat.clog (alphabetSize q k) (q * m))]
  rw [isTChannelDelCDCC_ones_iff hn1]
  intro c₁ hc₁ c₂ hc₂ y ⟨hcard, hy₁⟩ ⟨_, hy₂⟩
  exact eq_of_codePhiThreeD_common_output hq hk hm hc₁ hc₂ hy₁ hy₂ hcard

/-- **Unlabelled Theorem** (`φ_3^D`, redundancy): `codePhiThreeD q k m` has exact redundancy
$2 + \lceil \log_{Q_{q,k}}(q m) \rceil$. -/
theorem codeRedundancy_codePhiThreeD {q k m : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    codeRedundancy q k (markerCodeLen (alphabetSize q k) m 1 (q * m))
        (codePhiThreeD q k m hq hk hm) =
      2 + (Nat.ceil (Real.logb (alphabetSize q k : ℝ) ((q * m : ℕ) : ℝ)) : ℝ) := by
  have h := codeRedundancy_image_markerEncode (q := q) (k := k) (m := m) (t := 1) (p := q * m)
    (Q := alphabetSize q k) hq (two_le_alphabetSize hq hk) rfl
    (orderedLetterEquivFin q k (by omega)) (phiThreeDSyn q k m hq hm) (by nlinarith)
  simpa [codePhiThreeD, phiThreeD] using h

end UnlabelledPhi3D

/-! ### 4. `q`-ary `t-(1,...,1)`-CDCC (Theorem 5.6) -/

section Theorem56

/-- Reduced differential syndrome $\overline{\mathrm{vt}(\psi(\mathbf{x}))} =
\mathrm{vt}(\psi(\mathbf{x})) \bmod (q n) \in \{0, \dots, q n - 1\}$. -/
def overlinePsiVT {q n : ℕ} (hq : 1 ≤ q) (x : Fin n → Fin q) : ℕ :=
  finVT (psiSeq hq x) % (q * n)

theorem overlinePsiVT_def {q n : ℕ} (hq : 1 ≤ q) (x : Fin n → Fin q) :
    overlinePsiVT hq x = finVT (psiSeq hq x) % (q * n) :=
  rfl

theorem overlinePsiVT_lt {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (x : Fin n → Fin q) :
    overlinePsiVT hq x < q * n :=
  Nat.mod_lt _ (Nat.mul_pos hq hn)

theorem zmod_eq_of_overlinePsiVT_eq {q n p : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (hpn : q * n < p)
    {x y : Fin n → Fin q}
    (hmod : ((overlinePsiVT hq x : ℕ) : ZMod p) = ((overlinePsiVT hq y : ℕ) : ZMod p)) :
    (finVT (psiSeq hq x) : ZMod (q * n)) = (finVT (psiSeq hq y) : ZMod (q * n)) := by
  have : NeZero (q * n) := ⟨(Nat.mul_pos hq hn).ne'⟩
  have h1 : overlinePsiVT hq x < p := lt_trans (overlinePsiVT_lt hq hn x) hpn
  have h2 : overlinePsiVT hq y < p := lt_trans (overlinePsiVT_lt hq hn y) hpn
  have hval := congrArg ZMod.val hmod
  rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
  exact (ZMod.natCast_eq_natCast_iff _ _ (q * n)).mpr hval

/-- $q$-ary $t$-$(1,\dots,1)$-CDCC modulo prime $p > \max\{k - 1, q n\}$:
$\{\mathbf{c} \in \Phi_{q,k}^n : \sum_{i=1}^k i^j \overline{\mathrm{vt}(\psi(\mathbf{c}_i))}
\equiv a_j \pmod{p},\ 0 \le j < t\}$. -/
def codeQT1CDCC (q k n t p : ℕ) (hq : 1 ≤ q) (a : Fin t → ZMod p) :
    Finset (OrderedSeq q k n) :=
  Finset.univ.filter fun c ↦
    ∀ j : Fin t,
      ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val *
        (overlinePsiVT hq (seqRow c i) : ZMod p) = a j

@[simp]
theorem mem_codeQT1CDCC_iff {q k n t p : ℕ} (hq : 1 ≤ q) {a : Fin t → ZMod p}
    {c : OrderedSeq q k n} :
    c ∈ codeQT1CDCC q k n t p hq a ↔
      ∀ j : Fin t,
        ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val *
          (overlinePsiVT hq (seqRow c i) : ZMod p) = a j := by
  simp only [codeQT1CDCC, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Theorem 5.6** (`thm_qt1cdcc`, error correction): for $q \ge 2$, $n \ge 1$, and prime
$p > \max\{k - 1, q n\}$ (in particular $q, n \ge 3$ and $2 \le t \le k$), `codeQT1CDCC q k n t p`
is a $t$-$(1, \dots, 1)$-CDCC. -/
theorem isTChannelDelCDCC_codeQT1CDCC {q k n t p : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hp : p.Prime) (hpm : max (k - 1) (q * n) < p) (a : Fin t → ZMod p) :
    IsTChannelDelCDCC (fun _ : Fin t ↦ 1) (codeQT1CDCC q k n t p (by omega) a) := by
  classical
  have hpk : k ≤ p := by omega
  have hpn : q * n < p := lt_of_le_of_lt (le_max_right _ _) hpm
  rw [isTChannelDelCDCC_ones_iff hn]
  intro c₁ hc₁ c₂ hc₂ y ⟨hcard, hy₁⟩ ⟨_, hy₂⟩
  rw [mem_codeQT1CDCC_iff] at hc₁ hc₂
  let S := Finset.univ.filter fun i : Fin k ↦ (y i).length < n
  have h_undel : ∀ i ∉ S, seqRow c₁ i = seqRow c₂ i := fun i hi ↦
    undeleted_rows_eq_of_sublist (fun j ↦ (hy₁ j).1) (fun j ↦ (hy₂ j).1)
      (not_lt.mp fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  have hvt_all := vandermonde_eq_of_first_powers hp hpk hcard
    (f₁ := fun i ↦ (overlinePsiVT (by omega) (seqRow c₁ i) : ZMod p))
    (f₂ := fun i ↦ (overlinePsiVT (by omega) (seqRow c₂ i) : ZMod p))
    (fun i hi ↦ by rw [h_undel i hi])
    (fun j ↦ (hc₁ j).trans (hc₂ j).symm)
  refine OrderedSeq.ext_rows fun i ↦ ?_
  by_cases hi : i ∈ S
  · have hlt : (y i).length < n := (Finset.mem_filter.mp hi).2
    have hlen : (y i).length = n - 1 := by rcases (hy₁ i).2 with heq | hsub <;> [omega; exact hsub]
    obtain ⟨d₁, hd₁⟩ := sublist_ofFn_length_sub_one hn (hy₁ i).1 hlen
    obtain ⟨d₂, hd₂⟩ := sublist_ofFn_length_sub_one hn (hy₂ i).1 hlen
    have hmod := zmod_eq_of_overlinePsiVT_eq (by omega) hn hpn (hvt_all i)
    exact psi_vt_single_deletion_unique hq hn hmod (eq_of_listOfFn_eq (hd₁.symm.trans hd₂))
  · exact h_undel i hi

/-- **Theorem 5.6** (`thm_qt1cdcc`, redundancy bound): there exists $0 \le a_0, \dots, a_{t-1} < p$
such that `codeQT1CDCC q k n t p a` has redundancy at most $t \log_{Q_{q,k}}(p)$. -/
theorem exists_codeQT1CDCC_redundancy_le {q k n t p : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hp : p.Prime) (hpm : max (k - 1) (q * n) < p) :
    ∃ a : Fin t → Fin p,
      IsTChannelDelCDCC (fun _ : Fin t ↦ 1)
        (codeQT1CDCC q k n t p (by omega) (fun j ↦ (a j).val)) ∧
      0 < (codeQT1CDCC q k n t p (by omega) (fun j ↦ (a j).val)).card ∧
      codeRedundancy q k n (codeQT1CDCC q k n t p (by omega) (fun j ↦ (a j).val)) ≤
        (t : ℝ) * Real.logb (alphabetSize q k : ℝ) (p : ℝ) := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  let f : OrderedSeq q k n → Fin t → ZMod p := fun c j ↦
    ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val *
      (overlinePsiVT (by omega) (seqRow c i) : ZMod p)
  obtain ⟨aZ, hpos, hred⟩ := exists_codeRedundancy_le_of_partition hq hk f
  let a : Fin t → Fin p := fun j ↦ ⟨(aZ j).val, ZMod.val_lt (aZ j)⟩
  have ha_eq : (fun j : Fin t ↦ ((a j).val : ZMod p)) = aZ := funext fun j ↦ by simp [a]
  have hCeq : codeQT1CDCC q k n t p (by omega) (fun j ↦ (a j).val) =
      Finset.univ.filter fun c : OrderedSeq q k n ↦ f c = aZ := by
    ext c; simp [mem_codeQT1CDCC_iff, f, funext_iff, ← ha_eq]
  refine ⟨a, isTChannelDelCDCC_codeQT1CDCC hq hn hp hpm _, ?_, ?_⟩
  · rwa [hCeq]
  · rw [hCeq]
    have hcard : Fintype.card (Fin t → ZMod p) = p ^ t := by simp [ZMod.card]
    rw [hcard] at hred
    push_cast at hred
    have hlog : Real.logb (alphabetSize q k : ℝ) ((p : ℝ) ^ t) =
        (t : ℝ) * Real.logb (alphabetSize q k : ℝ) (p : ℝ) := Real.logb_pow _ _ _
    linarith [hred, hlog]

end Theorem56

/-! ### 5. `q`-ary marker-based `t-(1,...,1)`-CDCC (Construction 5.2 & Theorem 5.7) -/

section Construction52

/-- Parity syndrome map $(x, j) \mapsto \sum_{i=1}^k i^j \overline{\mathrm{vt}(\psi(x_i))} \bmod p$
for `phiFourD`. -/
def phiFourDSyn (q k m t p : ℕ) (hq : 2 ≤ q) (hp : 2 ≤ p)
    (x : OrderedSeq q k m) (j : Fin t) : Fin p :=
  have : NeZero p := ⟨by omega⟩
  ⟨(∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val *
    (overlinePsiVT (by omega) (seqRow x i) : ZMod p)).val, ZMod.val_lt _⟩

/-- **Construction 5.2** (`construction_qt1cdcc`): marker-based systematic encoding map
$\varphi_4^D : \Phi_{q,k}^m \to \Phi_{q,k}^n$ where $n = m + t(\lceil \log_{Q_{q,k}}(p) \rceil
+ 2)$. -/
noncomputable def phiFourD (q k m t p : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) (hp : 2 ≤ p) :
    OrderedSeq q k m → OrderedSeq q k (markerCodeLen (alphabetSize q k) m t p) :=
  markerEncode q k m t p (alphabetSize q k) hq (two_le_alphabetSize hq hk)
    (orderedLetterEquivFin q k (by omega)) (phiFourDSyn q k m t p hq hp)

/-- Explicit $q$-ary marker-based systematic code $\mathcal{C}_4^D = \mathrm{im}(\varphi_4^D)$. -/
noncomputable def codePhiFourD (q k m t p : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) (hp : 2 ≤ p) :
    Finset (OrderedSeq q k (markerCodeLen (alphabetSize q k) m t p)) :=
  Finset.univ.image (phiFourD q k m t p hq hk hp)

theorem phiFourD_injective {q k m t p : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hp : 2 ≤ p) :
    Function.Injective (phiFourD q k m t p hq hk hp) :=
  markerEncode_injective hq (two_le_alphabetSize hq hk)
    (orderedLetterEquivFin q k (by omega)) (phiFourDSyn q k m t p hq hp)

/-- **Theorem 5.7** (`thm_qt1cdcc2`, error correction): for $q \ge 3$ (in fact $q \ge 2$),
$2 \le t \le k$, $m \ge f(k, t)$, and prime $p > q m$, `codePhiFourD q k m t p` is a
$t$-$(1, \dots, 1)$-CDCC. -/
theorem isTChannelDelCDCC_codePhiFourD {q k m t p : ℕ} (hq : 2 ≤ q) (ht : 2 ≤ t) (htk : t ≤ k)
    (hm : subvanBound k t ≤ m) (hp : p.Prime) (hpm : q * m < p) :
    IsTChannelDelCDCC (fun _ : Fin t ↦ 1) (codePhiFourD q k m t p hq (by omega) hp.two_le) := by
  have hk_bound : k ≤ subvanBound k t := le_subvanBound_self ht htk
  have hm1 : 1 ≤ m := by omega
  have hmp : m < p := by nlinarith
  have hpf : subvanBound k t < p := lt_of_le_of_lt hm hmp
  let e := orderedLetterEquivFin q k (by omega)
  let rowSyn : (Fin m → Fin q) → ZMod p := fun u ↦ (overlinePsiVT (by omega) u : ZMod p)
  have hrec : ∀ (u₁ u₂ : Fin m → Fin q), rowSyn u₁ = rowSyn u₂ →
      ∀ (d₁ d₂ : Fin m), TauCeti.deleteAt u₁ d₁ = TauCeti.deleteAt u₂ d₂ → u₁ = u₂ :=
    fun u₁ u₂ hsyn d₁ d₂ hdel ↦
      psi_vt_single_deletion_unique hq hm1
        (zmod_eq_of_overlinePsiVT_eq (by omega) hm1 hpm hsyn) hdel
  have hmain := isTChannelDelCDCC_markerEncode_of_vandermonde (q := q) (k := k) (m := m) (t := t)
    (p := p) (Q := alphabetSize q k) hq htk ht hm1 hp hpf (two_le_alphabetSize hq (by omega))
    e rowSyn hrec
  have hsyn_eq : phiFourDSyn q k m t p hq hp.two_le =
      fun x j ↦
        have : Fact p.Prime := ⟨hp⟩
        ⟨(∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val * rowSyn (seqRow x i)).val,
          ZMod.val_lt _⟩ :=
    funext fun _ ↦ funext fun _ ↦ Fin.ext rfl
  change IsTChannelDelCDCC (fun _ : Fin t ↦ 1)
    (Finset.univ.image (markerEncode q k m t p (alphabetSize q k) hq
      (two_le_alphabetSize hq (by omega)) e (phiFourDSyn q k m t p hq hp.two_le)))
  rw [hsyn_eq]
  exact hmain

/-- **Theorem 5.7** (`thm_qt1cdcc2`, redundancy): `codePhiFourD q k m t p` has exact redundancy
$2t + t \lceil \log_{Q_{q,k}}(p) \rceil$. -/
theorem codeRedundancy_codePhiFourD {q k m t p : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hp : 2 ≤ p) :
    codeRedundancy q k (markerCodeLen (alphabetSize q k) m t p) (codePhiFourD q k m t p hq hk hp) =
      2 * (t : ℝ) + (t : ℝ) * (Nat.ceil (Real.logb (alphabetSize q k : ℝ) (p : ℝ)) : ℝ) :=
  codeRedundancy_image_markerEncode hq (two_le_alphabetSize hq hk) rfl
    (orderedLetterEquivFin q k (by omega)) (phiFourDSyn q k m t p hq hp) hp

end Construction52

end Papers.arxiv_2602_16406
