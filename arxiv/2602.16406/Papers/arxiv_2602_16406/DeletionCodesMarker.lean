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
public import Papers.arxiv_2602_16406.VandermondeSchur

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marker-Based Composite-Deletion Correcting Codes

Formalization of the reusable marker-based $t$-$(1, \dots, 1)$-CDCC framework and Section 5.2
(`Construction 5.1` and `Theorem 5.3`) of *Bounds and Constructions of Codes for Ordered Composite
DNA Sequences* (`arXiv:2602.16406v1`):
1. **Reusable marker encoder and localization**: `markerCodeLen`, `markerEncode`, $01$-probe
   characterization `markerProbe_iff`, prefix deletion bridge `markerFirstSeg_deleteAt`,
   redundancy formula `codeRedundancy_image_markerEncode`, and general Vandermonde-inversion
   soundness theorem `isTChannelDelCDCC_markerEncode_of_vandermonde`.
2. **Binary marker-based systematic `t-(1,...,1)`-CDCC** (`Construction 5.1` and `Theorem 5.3`):
   `phiTwoD`, `codePhiTwoD`, injectivity `phiTwoD_injective`, error-correction proof
   `isTChannelDelCDCC_codePhiTwoD` via `VandermondeSchur.lean`, and exact redundancy
   `2t + t * ⌈log_{k+1}(p)⌉` (`codeRedundancy_codePhiTwoD`).

## Main declarations

* `markerCodeLen`, `markerEncode`, `markerEncode_lt`, `markerEncode_zero`, `markerEncode_one`,
  `markerEncode_parity`, `markerEncode_injective`, `codeRedundancy_image_markerEncode`,
  `markerProbe_iff`, `markerFirstSeg_deleteAt`, `isTChannelDelCDCC_markerEncode_of_vandermonde`:
  alphabet-general marker framework.
* `phiTwoDEquiv`, `phiTwoDSyn`, `phiTwoD`, `codePhiTwoD`, `phiTwoD_injective`,
  `isTChannelDelCDCC_codePhiTwoD`, `codeRedundancy_codePhiTwoD`: Construction 5.1 and Theorem 5.3.

## Source correspondence

* `main.tex`, Section 5.2 (`\label{construction_t1cdcc}`,
  `\label{thm_t1cdcc2}`, lines 1128–1205).
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset

/-! ### 1. Reusable marker-based `t-(1,...,1)`-CDCC framework -/

section MarkerFramework

/-- Codeword length $n = m + t(\lceil \log_Q(p) \rceil + 2)$ of a marker-based $t$-channel
construction. -/
def markerCodeLen (Q m t p : ℕ) : ℕ :=
  m + t * (Nat.clog Q p + 2)

theorem markerCodeLen_def (Q m t p : ℕ) :
    markerCodeLen Q m t p = m + t * (Nat.clog Q p + 2) :=
  rfl

theorem markerProbe_lt {Q m t p : ℕ} {j : ℕ} (hj : j < t) :
    m + j * (Nat.clog Q p + 2) < markerCodeLen Q m t p - 1 := by
  have hstep : (j + 1) * (Nat.clog Q p + 2) ≤ t * (Nat.clog Q p + 2) :=
    Nat.mul_le_mul_right _ hj
  have h1 : (j + 1) * (Nat.clog Q p + 2) = j * (Nat.clog Q p + 2) + Nat.clog Q p + 2 := by ring
  rw [markerCodeLen_def]
  omega

theorem markerParity_lt {Q m t p : ℕ} {j r : ℕ} (hj : j < t) (hr : r < Nat.clog Q p) :
    m + j * (Nat.clog Q p + 2) + 2 + r < markerCodeLen Q m t p := by
  have hstep : (j + 1) * (Nat.clog Q p + 2) ≤ t * (Nat.clog Q p + 2) :=
    Nat.mul_le_mul_right _ hj
  have h1 : (j + 1) * (Nat.clog Q p + 2) = j * (Nat.clog Q p + 2) + Nat.clog Q p + 2 := by ring
  rw [markerCodeLen_def]
  omega

/-- Reusable marker-based systematic encoder $\varphi^D : \Phi_{q,k}^m \to \Phi_{q,k}^n$ storing
$t$ parity syndromes $\mathrm{syn}(\mathbf{x})_j \in \mathrm{Fin}\, p$ separated by $01$-column
markers. -/
def markerEncode (q k m t p Q : ℕ) (hq : 2 ≤ q) (hQ : 2 ≤ Q)
    (e : OrderedLetter q k ≃ Fin Q) (syn : OrderedSeq q k m → Fin t → Fin p)
    (x : OrderedSeq q k m) : OrderedSeq q k (markerCodeLen Q m t p) :=
  let Δ := Nat.clog Q p
  fun col ↦
    if hcol : col.val < m then x ⟨col.val, hcol⟩
    else
      let offset := col.val - m
      let j := offset / (Δ + 2)
      let pos := offset % (Δ + 2)
      if h0 : pos = 0 then zeroLetter q k (by omega)
      else if h1 : pos = 1 then oneLetter q k hq
      else
        have hlt : col.val < m + t * (Δ + 2) := by simpa [markerCodeLen_def] using col.isLt
        have hj : j < t := Nat.div_lt_of_lt_mul (by
          have : offset < t * (Δ + 2) := by dsimp [offset]; omega
          simpa [mul_comm] using this)
        have hpos_lt : pos < Δ + 2 := Nat.mod_lt _ (by omega)
        e.symm (expanSeq Q Δ (by omega) (syn x ⟨j, hj⟩).val ⟨pos - 2, by omega⟩)

theorem markerEncode_lt {q k m t p Q : ℕ} (hq : 2 ≤ q) (hQ : 2 ≤ Q)
    (e : OrderedLetter q k ≃ Fin Q) (syn : OrderedSeq q k m → Fin t → Fin p)
    (x : OrderedSeq q k m) (u : Fin m) :
    markerEncode q k m t p Q hq hQ e syn x ⟨u.val, by rw [markerCodeLen_def]; omega⟩ = x u := by
  simp [markerEncode, u.isLt]

theorem markerEncode_zero {q k m t p Q : ℕ} (hq : 2 ≤ q) (hQ : 2 ≤ Q)
    (e : OrderedLetter q k ≃ Fin Q) (syn : OrderedSeq q k m → Fin t → Fin p)
    (x : OrderedSeq q k m) (j : Fin t) :
    markerEncode q k m t p Q hq hQ e syn x
      ⟨m + j.val * (Nat.clog Q p + 2), by
        have := markerProbe_lt (Q := Q) (m := m) (p := p) j.isLt; omega⟩ =
      zeroLetter q k (by omega) := by
  simp [markerEncode, show ¬ m + j.val * (Nat.clog Q p + 2) < m by omega]

theorem markerEncode_one {q k m t p Q : ℕ} (hq : 2 ≤ q) (hQ : 2 ≤ Q)
    (e : OrderedLetter q k ≃ Fin Q) (syn : OrderedSeq q k m → Fin t → Fin p)
    (x : OrderedSeq q k m) (j : Fin t) :
    markerEncode q k m t p Q hq hQ e syn x
      ⟨m + j.val * (Nat.clog Q p + 2) + 1, by
        have := markerProbe_lt (Q := Q) (m := m) (p := p) j.isLt; omega⟩ =
      oneLetter q k hq := by
  have hsub : m + j.val * (Nat.clog Q p + 2) + 1 - m = 1 + j.val * (Nat.clog Q p + 2) := by omega
  have hmod : (1 + j.val * (Nat.clog Q p + 2)) % (Nat.clog Q p + 2) = 1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  simp [markerEncode, show ¬ m + j.val * (Nat.clog Q p + 2) + 1 < m by omega, hsub, hmod]

theorem markerEncode_parity {q k m t p Q : ℕ} (hq : 2 ≤ q) (hQ : 2 ≤ Q)
    (e : OrderedLetter q k ≃ Fin Q) (syn : OrderedSeq q k m → Fin t → Fin p)
    (x : OrderedSeq q k m) (j : Fin t) (r : Fin (Nat.clog Q p)) :
    markerEncode q k m t p Q hq hQ e syn x
      ⟨m + j.val * (Nat.clog Q p + 2) + 2 + r.val, markerParity_lt j.isLt r.isLt⟩ =
      e.symm (expanSeq Q (Nat.clog Q p) (by omega) (syn x j).val r) := by
  have hsub : m + j.val * (Nat.clog Q p + 2) + 2 + r.val - m =
      (r.val + 2) + j.val * (Nat.clog Q p + 2) := by omega
  have hr2 : r.val + 2 < Nat.clog Q p + 2 := by have := r.isLt; omega
  have hdiv : ((r.val + 2) + j.val * (Nat.clog Q p + 2)) / (Nat.clog Q p + 2) = j.val := by
    rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr2, zero_add]
  have hmod : ((r.val + 2) + j.val * (Nat.clog Q p + 2)) % (Nat.clog Q p + 2) = r.val + 2 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr2]
  simp only [markerEncode, show ¬ m + j.val * (Nat.clog Q p + 2) + 2 + r.val < m by omega,
    ↓reduceDIte, hsub, hmod, show r.val + 2 ≠ 0 by omega, show r.val + 2 ≠ 1 by omega]
  congr 2
  exact congrArg (fun a : Fin t ↦ (syn x a).val) (Fin.ext hdiv)

theorem markerEncode_injective {q k m t p Q : ℕ} (hq : 2 ≤ q) (hQ : 2 ≤ Q)
    (e : OrderedLetter q k ≃ Fin Q) (syn : OrderedSeq q k m → Fin t → Fin p) :
    Function.Injective (markerEncode q k m t p Q hq hQ e syn) := by
  intro x₁ x₂ heq
  ext u i
  have hcol := congrFun heq ⟨u.val, by rw [markerCodeLen_def]; omega⟩
  rw [markerEncode_lt, markerEncode_lt] at hcol
  exact congrArg Fin.val (congrArg (fun σ : OrderedLetter q k ↦ σ.vec i) hcol)

theorem codeRedundancy_image_markerEncode {q k m t p Q : ℕ} (hq : 2 ≤ q)
    (hQ : 2 ≤ Q) (hQeq : alphabetSize q k = Q) (e : OrderedLetter q k ≃ Fin Q)
    (syn : OrderedSeq q k m → Fin t → Fin p) (hp : 2 ≤ p) :
    codeRedundancy q k (markerCodeLen Q m t p)
        (Finset.univ.image (markerEncode q k m t p Q hq hQ e syn)) =
      2 * (t : ℝ) + (t : ℝ) * (Nat.ceil (Real.logb (Q : ℝ) (p : ℝ)) : ℝ) := by
  have hcard : (Finset.univ.image (markerEncode q k m t p Q hq hQ e syn)).card = Q ^ m := by
    rw [Finset.card_image_of_injective _ (markerEncode_injective hq hQ e syn),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_orderedLetter q k (by omega),
      hQeq]
  have hQ1 : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 1 < Q)
  rw [codeRedundancy_def, hQeq, hcard, markerCodeLen_def]
  push_cast
  rw [pow_add, mul_div_cancel_left₀ _ (by positivity), Real.logb_pow,
    Real.logb_self_eq_one hQ1, mul_one, ← natCeil_logb_eq_clog hQ (by omega)]
  push_cast; ring

/-- Probe characterization of the $01$ marker at block `j` under one deletion at `d`. -/
theorem markerProbe_iff {q k m t p Q : ℕ} (hq : 2 ≤ q) (hQ : 2 ≤ Q)
    (e : OrderedLetter q k ≃ Fin Q) (syn : OrderedSeq q k m → Fin t → Fin p)
    (x : OrderedSeq q k m) (i : Fin k) (d : Fin (markerCodeLen Q m t p)) (j : Fin t) :
    let pos : Fin (markerCodeLen Q m t p - 1) :=
      ⟨m + j.val * (Nat.clog Q p + 2), markerProbe_lt j.isLt⟩
    (TauCeti.deleteAt (seqRow (markerEncode q k m t p Q hq hQ e syn x) i) d pos =
        ⟨1, by omega⟩ ↔ d.val ≤ pos.val) ∧
    (TauCeti.deleteAt (seqRow (markerEncode q k m t p Q hq hQ e syn x) i) d pos =
        ⟨0, by omega⟩ ↔ pos.val < d.val) := by
  intro pos
  rw [TauCeti.deleteAt_apply]
  rcases le_or_gt d.val pos.val with hle | hgt
  · have hfin : Fin.deleteIdx d pos = ⟨m + j.val * (Nat.clog Q p + 2) + 1,
        by have := markerProbe_lt (Q := Q) (m := m) (p := p) j.isLt; omega⟩ :=
      Fin.ext (Fin.deleteIdx_of_ge hle)
    rw [hfin, seqRow_apply, markerEncode_one, oneLetter_vec]
    have h01 : (⟨1, by omega⟩ : Fin q) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    exact ⟨⟨fun _ ↦ hle, fun _ ↦ rfl⟩, ⟨fun h ↦ False.elim (h01 h), fun h ↦ by omega⟩⟩
  · have hfin : Fin.deleteIdx d pos = ⟨m + j.val * (Nat.clog Q p + 2),
        by have := markerProbe_lt (Q := Q) (m := m) (p := p) j.isLt; omega⟩ :=
      Fin.ext (Fin.deleteIdx_of_lt hgt)
    rw [hfin, seqRow_apply, markerEncode_zero, zeroLetter_vec]
    have h01 : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    exact ⟨⟨fun h ↦ False.elim (h01 h), fun h ↦ by omega⟩, ⟨fun _ ↦ hgt, fun _ ↦ rfl⟩⟩

/-- When a deletion `d` in row `i` satisfies `d.val ≤ m`, the prefix `0 .. m - 2` is a single
deletion of `seqRow x i`. -/
theorem markerFirstSeg_deleteAt {q k m t p Q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    (hQ : 2 ≤ Q) (e : OrderedLetter q k ≃ Fin Q) (syn : OrderedSeq q k m → Fin t → Fin p)
    (x : OrderedSeq q k m) (i : Fin k) {d : Fin (markerCodeLen Q m t p)} (hd : d.val ≤ m) :
    let d' : Fin m := ⟨min d.val (m - 1), by omega⟩
    ∀ u : Fin (m - 1),
      TauCeti.deleteAt (seqRow (markerEncode q k m t p Q hq hQ e syn x) i) d
          ⟨u.val, by
            have := u.isLt
            have hle : m ≤ markerCodeLen Q m t p := by rw [markerCodeLen_def]; omega
            omega⟩ =
        TauCeti.deleteAt (seqRow x i) d' u := by
  intro d' u
  rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply]
  rcases lt_or_ge u.val d.val with hlt | hge
  · have hd'_gt : u.val < d'.val := by have := u.isLt; dsimp [d']; omega
    have hfin1 : Fin.deleteIdx d ⟨u.val, by
          have := u.isLt; have hle : m ≤ markerCodeLen Q m t p := by rw [markerCodeLen_def]; omega
          omega⟩ =
        ⟨u.val, by rw [markerCodeLen_def]; have := u.isLt; omega⟩ :=
      Fin.ext (Fin.deleteIdx_of_lt hlt)
    have hfin2 : Fin.deleteIdx d' u = ⟨u.val, by have := u.isLt; omega⟩ :=
      Fin.ext (Fin.deleteIdx_of_lt hd'_gt)
    rw [hfin1, seqRow_apply, markerEncode_lt hq hQ e syn x ⟨u.val, by have := u.isLt; omega⟩,
      hfin2, seqRow_apply]
  · have hd'_le : d'.val ≤ u.val := by dsimp [d']; omega
    have hfin1 : Fin.deleteIdx d ⟨u.val, by
          have := u.isLt; have hle : m ≤ markerCodeLen Q m t p := by rw [markerCodeLen_def]; omega
          omega⟩ =
        ⟨u.val + 1, by rw [markerCodeLen_def]; have := u.isLt; omega⟩ :=
      Fin.ext (Fin.deleteIdx_of_ge hge)
    have hfin2 : Fin.deleteIdx d' u = ⟨u.val + 1, by have := u.isLt; omega⟩ :=
      Fin.ext (Fin.deleteIdx_of_ge hd'_le)
    rw [hfin1, seqRow_apply,
      markerEncode_lt hq hQ e syn x ⟨u.val + 1, by have := u.isLt; omega⟩, hfin2, seqRow_apply]

private lemma deleteAt_agree_of_idx {q n : ℕ} {r₁ r₂ : Fin n → Fin q} {d₁ d₂ : Fin n}
    (hdel : TauCeti.deleteAt r₁ d₁ = TauCeti.deleteAt r₂ d₂) {c : Fin n}
    {p₁ p₂ : Fin (n - 1)} (hp : p₁ = p₂)
    (h1 : Fin.deleteIdx d₁ p₁ = c) (h2 : Fin.deleteIdx d₂ p₂ = c) : r₁ c = r₂ c := by
  have heq := congrFun hdel p₁
  rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply, h1] at heq
  rw [hp, h2] at heq
  exact heq

/-- Reusable segment-localization and Vandermonde-inversion soundness theorem for marker-based
$t$-$(1, \dots, 1)$-CDCCs over any alphabet size `q ≥ 2`. -/
theorem isTChannelDelCDCC_markerEncode_of_vandermonde {q k m t p Q : ℕ}
    (hq : 2 ≤ q) (hk : t ≤ k) (ht : 2 ≤ t) (hm : 1 ≤ m) (hp : p.Prime)
    (hpf : subvanBound k t < p) (hQ : 2 ≤ Q) (e : OrderedLetter q k ≃ Fin Q)
    (rowSyn : (Fin m → Fin q) → ZMod p)
    (hrecover : ∀ (u₁ u₂ : Fin m → Fin q), rowSyn u₁ = rowSyn u₂ →
      ∀ (d₁ d₂ : Fin m), TauCeti.deleteAt u₁ d₁ = TauCeti.deleteAt u₂ d₂ → u₁ = u₂) :
    let syn : OrderedSeq q k m → Fin t → Fin p := fun x j ↦
      ⟨(∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val * rowSyn (seqRow x i)).val,
        by have : Fact p.Prime := ⟨hp⟩; exact ZMod.val_lt _⟩
    IsTChannelDelCDCC (fun _ : Fin t ↦ 1)
      (Finset.univ.image (markerEncode q k m t p Q hq hQ e syn)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  intro syn
  set Δ := Nat.clog Q p
  set n := markerCodeLen Q m t p
  have hm_lt_n : m < n := by
    have ht0 : 0 < t := by omega
    have hΔ0 : 0 < Δ + 2 := by omega
    nlinarith [markerCodeLen_def Q m t p]
  have hn1 : 1 ≤ n := by omega
  rw [isTChannelDelCDCC_ones_iff hn1]
  intro c₁ hc₁ c₂ hc₂ y ⟨hcard, hy₁⟩ ⟨_, hy₂⟩
  rcases Finset.mem_image.mp hc₁ with ⟨x₁, _, rfl⟩
  rcases Finset.mem_image.mp hc₂ with ⟨x₂, _, rfl⟩
  set c₁ := markerEncode q k m t p Q hq hQ e syn x₁
  set c₂ := markerEncode q k m t p Q hq hQ e syn x₂
  let S := Finset.univ.filter fun i : Fin k ↦ (y i).length < n
  have h_undel : ∀ i ∉ S, seqRow c₁ i = seqRow c₂ i := fun i hi ↦
    undeleted_rows_eq_of_sublist (fun j ↦ (hy₁ j).1) (fun j ↦ (hy₂ j).1)
      (not_lt.mp fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  have h_undel_x : ∀ i ∉ S, seqRow x₁ i = seqRow x₂ i := fun i hi ↦ by
    ext u
    have hcu := congrFun (h_undel i hi) ⟨u.val, by rw [markerCodeLen_def]; omega⟩
    simpa [c₁, c₂, seqRow_apply, markerEncode_lt] using congrArg Fin.val hcu
  have hS_del : ∀ i ∈ S, ∃ d₁ d₂ : Fin n,
      y i = List.ofFn (TauCeti.deleteAt (seqRow c₁ i) d₁) ∧
      y i = List.ofFn (TauCeti.deleteAt (seqRow c₂ i) d₂) := by
    intro i hi
    have hlt : (y i).length < n := (Finset.mem_filter.mp hi).2
    have hlen : (y i).length = n - 1 := by rcases (hy₁ i).2 with heq | hsub <;> [omega; exact hsub]
    obtain ⟨d₁, hd₁⟩ := sublist_ofFn_length_sub_one hn1 (hy₁ i).1 hlen
    obtain ⟨d₂, hd₂⟩ := sublist_ofFn_length_sub_one hn1 (hy₂ i).1 hlen
    exact ⟨d₁, d₂, hd₁, hd₂⟩
  let d₁Fun : (i : Fin k) → i ∈ S → Fin n := fun i hi ↦ Classical.choose (hS_del i hi)
  let d₂Fun : (i : Fin k) → i ∈ S → Fin n :=
    fun i hi ↦ Classical.choose (Classical.choose_spec (hS_del i hi))
  have hd_spec : ∀ (i : Fin k) (hi : i ∈ S),
      TauCeti.deleteAt (seqRow c₁ i) (d₁Fun i hi) =
        TauCeti.deleteAt (seqRow c₂ i) (d₂Fun i hi) := fun i hi ↦ by
    have h := Classical.choose_spec (Classical.choose_spec (hS_del i hi))
    exact eq_of_listOfFn_eq (h.1.symm.trans h.2)
  have hd_probe_iff : ∀ (i : Fin k) (hi : i ∈ S) (j : Fin t),
      (d₁Fun i hi).val ≤ m + j.val * (Δ + 2) ↔ (d₂Fun i hi).val ≤ m + j.val * (Δ + 2) := by
    intro i hi j
    let pos : Fin (n - 1) := ⟨m + j.val * (Δ + 2), markerProbe_lt j.isLt⟩
    have h1 := (markerProbe_iff hq hQ e syn x₁ i (d₁Fun i hi) j).1
    have h2 := (markerProbe_iff hq hQ e syn x₂ i (d₂Fun i hi) j).1
    have heq := congrFun (hd_spec i hi) pos
    change TauCeti.deleteAt (seqRow c₁ i) (d₁Fun i hi) pos =
        TauCeti.deleteAt (seqRow c₂ i) (d₂Fun i hi) pos at heq
    exact h1.symm.trans (by rw [heq]; exact h2)
  let I : Finset (Fin k) := S.attach.filter (fun i ↦ (d₁Fun i.1 i.2).val ≤ m) |>.image Subtype.val
  have hI_sub : I ⊆ S := fun i hi ↦ by
    rcases Finset.mem_image.mp hi with ⟨⟨i', hi'⟩, _, rfl⟩; exact hi'
  have hmem_I : ∀ (i : Fin k) (hi : i ∈ S), i ∈ I ↔ (d₁Fun i hi).val ≤ m := fun i hi ↦ by
    constructor
    · intro hm_i
      rcases Finset.mem_image.mp hm_i with ⟨⟨i', hi'⟩, hf, heq⟩
      dsimp only at heq; subst heq
      exact (Finset.mem_filter.mp hf).2
    · intro hle
      exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hle⟩, rfl⟩
  have hnotI_x : ∀ i ∉ I, seqRow x₁ i = seqRow x₂ i := fun i hi ↦ by
    by_cases hiS : i ∈ S
    · have hnot1 : ¬ (d₁Fun i hiS).val ≤ m := by rwa [← hmem_I i hiS]
      have hnot2 : ¬ (d₂Fun i hiS).val ≤ m := by
        have hp0 := hd_probe_iff i hiS ⟨0, by omega⟩
        simp only [zero_mul, add_zero] at hp0; rwa [← hp0]
      ext u
      let pos : Fin (n - 1) := ⟨u.val, by have := u.isLt; omega⟩
      let col : Fin n := ⟨u.val, by dsimp only [n]; rw [markerCodeLen_def]; have := u.isLt; omega⟩
      have hlt1 : u.val < (d₁Fun i hiS).val := by have := u.isLt; omega
      have hlt2 : u.val < (d₂Fun i hiS).val := by have := u.isLt; omega
      have hcol_eq := deleteAt_agree_of_idx (hd_spec i hiS) rfl
        (Fin.ext (Fin.deleteIdx_of_lt hlt1) : Fin.deleteIdx (d₁Fun i hiS) pos = col)
        (Fin.ext (Fin.deleteIdx_of_lt hlt2) : Fin.deleteIdx (d₂Fun i hiS) pos = col)
      simpa [c₁, c₂, col, seqRow_apply, markerEncode_lt] using congrArg Fin.val hcol_eq
    · exact h_undel_x i hiS
  by_cases hI0 : I.card = 0
  · have hx_eq : x₁ = x₂ := OrderedSeq.ext_rows fun i ↦
      hnotI_x i (by rw [Finset.card_eq_zero.mp hI0]; exact Finset.notMem_empty i)
    dsimp only [c₁, c₂]
    rw [hx_eq]
  · let segFun : Fin k → Fin t := fun i ↦
      if hi : i ∈ S \ I then
        let hiS := (Finset.mem_sdiff.mp hi).1
        let J_i := Finset.univ.filter fun j : Fin t ↦ m + j.val * (Δ + 2) < (d₁Fun i hiS).val
        have hJ_ne : J_i.Nonempty := ⟨⟨0, by omega⟩, by
          simp only [J_i, Finset.mem_filter, Finset.mem_univ, zero_mul, add_zero, true_and]
          have := (hmem_I i hiS).not.mp (Finset.mem_sdiff.mp hi).2; omega⟩
        J_i.max' hJ_ne
      else ⟨0, by omega⟩
    let J_avail : Finset (Fin t) := Finset.univ \ (S \ I).image segFun
    have hI_le_avail : I.card ≤ J_avail.card := by
      have hcard_img : ((S \ I).image segFun).card ≤ (S \ I).card := Finset.card_image_le
      have hcard_sdiff := Finset.card_sdiff_of_subset hI_sub
      have hI_le_S : I.card ≤ S.card := Finset.card_le_card hI_sub
      have hS_le : S.card ≤ t := hcard
      dsimp only [J_avail]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    set s := I.card
    have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hI0
    have hst : s ≤ t := (Finset.card_le_card hI_sub).trans hcard
    obtain ⟨J_sub, hJ_sub_set, hJ_sub_card⟩ := Finset.exists_subset_card_eq hI_le_avail
    have hparity_eq : ∀ j ∈ J_sub, syn x₁ j = syn x₂ j := by
      intro j hj_sub
      have hj_not_seg : ∀ i ∈ S \ I, j ≠ segFun i := fun i hi hjeq ↦
        (Finset.mem_sdiff.mp (hJ_sub_set hj_sub)).2 (hjeq ▸ Finset.mem_image_of_mem segFun hi)
      have hcol_eq : ∀ r : Fin Δ,
          c₁ ⟨m + j.val * (Δ + 2) + 2 + r.val, markerParity_lt j.isLt r.isLt⟩ =
          c₂ ⟨m + j.val * (Δ + 2) + 2 + r.val, markerParity_lt j.isLt r.isLt⟩ := by
        intro r
        refine OrderedLetter.ext (funext fun i ↦ ?_)
        let col : Fin n := ⟨m + j.val * (Δ + 2) + 2 + r.val, markerParity_lt j.isLt r.isLt⟩
        change seqRow c₁ i col = seqRow c₂ i col
        by_cases hiS : i ∈ S
        · by_cases hiI : i ∈ I
          · have hd1 := (hmem_I i hiS).mp hiI
            have hd2 : (d₂Fun i hiS).val ≤ m := by
              have hp0 := hd_probe_iff i hiS ⟨0, by omega⟩
              simp only [zero_mul, add_zero] at hp0; exact hp0.mp hd1
            have hmlt : m + j.val * (Δ + 2) + 2 + r.val < n := markerParity_lt j.isLt r.isLt
            let pos : Fin (n - 1) := ⟨m + j.val * (Δ + 2) + 1 + r.val, by omega⟩
            have hpos1 : (d₁Fun i hiS).val ≤ pos.val := by dsimp [pos]; omega
            have hpos2 : (d₂Fun i hiS).val ≤ pos.val := by dsimp [pos]; omega
            have h1 : Fin.deleteIdx (d₁Fun i hiS) pos = col :=
              Fin.ext (by rw [Fin.deleteIdx_of_ge hpos1]; dsimp [pos, col]; omega)
            have h2 : Fin.deleteIdx (d₂Fun i hiS) pos = col :=
              Fin.ext (by rw [Fin.deleteIdx_of_ge hpos2]; dsimp [pos, col]; omega)
            exact deleteAt_agree_of_idx (hd_spec i hiS) rfl h1 h2
          · have hi_sdiff : i ∈ S \ I := Finset.mem_sdiff.mpr ⟨hiS, hiI⟩
            let J_i := Finset.univ.filter fun j' : Fin t ↦ m + j'.val * (Δ + 2) < (d₁Fun i hiS).val
            have hJ_ne : J_i.Nonempty := ⟨⟨0, by omega⟩, by
              simp only [J_i, Finset.mem_filter, Finset.mem_univ, zero_mul, add_zero, true_and]
              have := (hmem_I i hiS).not.mp hiI; omega⟩
            have hseg_eq : segFun i = J_i.max' hJ_ne := dite_eq_left hi_sdiff
            have hmem_seg : segFun i ∈ J_i := by rw [hseg_eq]; exact Finset.max'_mem J_i hJ_ne
            have hseg_lt : m + (segFun i).val * (Δ + 2) < (d₁Fun i hiS).val :=
              (Finset.mem_filter.mp hmem_seg).2
            rcases lt_or_gt_of_ne (hj_not_seg i hi_sdiff) with hlt | hgt
            · have hstep : (j.val + 1) * (Δ + 2) ≤ (segFun i).val * (Δ + 2) :=
                Nat.mul_le_mul_right _ hlt
              have hlt1 : col.val < (d₁Fun i hiS).val := by have := r.isLt; dsimp [col]; nlinarith
              have hlt2 : col.val < (d₂Fun i hiS).val := by
                have hp_seg := hd_probe_iff i hiS (segFun i)
                have hnot2 : ¬ (d₂Fun i hiS).val ≤ m + (segFun i).val * (Δ + 2) := by
                  rw [← hp_seg]; omega
                have := r.isLt; dsimp [col]; nlinarith
              let pos : Fin (n - 1) := ⟨m + j.val * (Δ + 2) + 2 + r.val, by
                dsimp only [col] at hlt1; have := (d₁Fun i hiS).isLt; omega⟩
              have hlt1' : pos.val < (d₁Fun i hiS).val := by dsimp [pos]; exact hlt1
              have hlt2' : pos.val < (d₂Fun i hiS).val := by dsimp [pos]; exact hlt2
              have h1 : Fin.deleteIdx (d₁Fun i hiS) pos = col :=
                Fin.ext (Fin.deleteIdx_of_lt hlt1')
              have h2 : Fin.deleteIdx (d₂Fun i hiS) pos = col :=
                Fin.ext (Fin.deleteIdx_of_lt hlt2')
              exact deleteAt_agree_of_idx (hd_spec i hiS) rfl h1 h2
            · have hnot_mem : j ∉ J_i := fun hm_j ↦
                not_le_of_gt hgt (by rw [hseg_eq]; exact Finset.le_max' J_i j hm_j)
              have hd1 : (d₁Fun i hiS).val ≤ m + j.val * (Δ + 2) := by
                by_contra hcon
                exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hcon⟩)
              have hd2 : (d₂Fun i hiS).val ≤ m + j.val * (Δ + 2) := (hd_probe_iff i hiS j).mp hd1
              have hmlt : m + j.val * (Δ + 2) + 2 + r.val < n := markerParity_lt j.isLt r.isLt
              let pos : Fin (n - 1) := ⟨m + j.val * (Δ + 2) + 1 + r.val, by omega⟩
              have hpos1 : (d₁Fun i hiS).val ≤ pos.val := by dsimp [pos]; omega
              have hpos2 : (d₂Fun i hiS).val ≤ pos.val := by dsimp [pos]; omega
              have h1 : Fin.deleteIdx (d₁Fun i hiS) pos = col :=
                Fin.ext (by rw [Fin.deleteIdx_of_ge hpos1]; dsimp [pos, col]; omega)
              have h2 : Fin.deleteIdx (d₂Fun i hiS) pos = col :=
                Fin.ext (by rw [Fin.deleteIdx_of_ge hpos2]; dsimp [pos, col]; omega)
              exact deleteAt_agree_of_idx (hd_spec i hiS) rfl h1 h2
        · exact congrFun (h_undel i hiS) col
      have hexp : expanSeq Q Δ (by omega) (syn x₁ j).val =
          expanSeq Q Δ (by omega) (syn x₂ j).val := by
        ext r
        have hcr := hcol_eq r
        dsimp only [c₁, c₂] at hcr
        rw [markerEncode_parity, markerEncode_parity] at hcr
        exact congrArg Fin.val (e.symm.injective hcr)
      have hp_lt := Nat.le_pow_clog (by omega : 1 < Q) p
      exact Fin.ext (expanSeq_injOn (by omega)
        (lt_of_lt_of_le (syn x₁ j).isLt hp_lt) (lt_of_lt_of_le (syn x₂ j).isLt hp_lt) hexp)
    have hI_syn := vandermonde_eq_of_subvan ht hk hp hpf hs1 hst rfl hJ_sub_card
      (f₁ := fun i ↦ rowSyn (seqRow x₁ i)) (f₂ := fun i ↦ rowSyn (seqRow x₂ i))
      (fun i hi ↦ by rw [hnotI_x i hi])
      (fun j hj ↦ by
        simpa [syn] using congrArg (fun z : Fin p ↦ (z.val : ZMod p)) (hparity_eq j hj))
    have hI_x : ∀ i ∈ I, seqRow x₁ i = seqRow x₂ i := fun i hi ↦ by
      have hiS := hI_sub hi
      have hd1 := (hmem_I i hiS).mp hi
      have hd2 : (d₂Fun i hiS).val ≤ m := by
        have hp0 := hd_probe_iff i hiS ⟨0, by omega⟩
        simp only [zero_mul, add_zero] at hp0; exact hp0.mp hd1
      let d'₁ : Fin m := ⟨min (d₁Fun i hiS).val (m - 1), by omega⟩
      let d'₂ : Fin m := ⟨min (d₂Fun i hiS).val (m - 1), by omega⟩
      have hdel_x : TauCeti.deleteAt (seqRow x₁ i) d'₁ = TauCeti.deleteAt (seqRow x₂ i) d'₂ := by
        funext r
        have h1 := markerFirstSeg_deleteAt hm hq hQ e syn x₁ i hd1 r
        have h2 := markerFirstSeg_deleteAt hm hq hQ e syn x₂ i hd2 r
        have hle_m : m ≤ markerCodeLen Q m t p := by rw [markerCodeLen_def]; omega
        have heq := congrFun (hd_spec i hiS) ⟨r.val, by have := r.isLt; omega⟩
        exact h1.symm.trans (heq.trans h2)
      exact hrecover (seqRow x₁ i) (seqRow x₂ i) (hI_syn i hi) d'₁ d'₂ hdel_x
    have hx_eq : x₁ = x₂ := OrderedSeq.ext_rows fun i ↦
      if hi : i ∈ I then hI_x i hi else hnotI_x i hi
    dsimp only [c₁, c₂]
    rw [hx_eq]

end MarkerFramework

/-! ### 2. Binary marker-based `t-(1,...,1)`-CDCC (Construction 5.1 & Theorem 5.3) -/

section Construction51

/-- Canonical bijection $\Phi_{2,k} \simeq \Sigma_{k+1}$ used in `phiTwoD`. -/
noncomputable def phiTwoDEquiv (k : ℕ) : OrderedLetter 2 k ≃ Fin (k + 1) :=
  (orderedLetterEquivFin 2 k (by decide)).trans (finCongr (alphabetSize_two k))

/-- Parity syndrome map $(x, j) \mapsto \sum_{i=1}^k i^j \mathrm{vt}(x_i) \pmod p$ for `phiTwoD`. -/
def phiTwoDSyn (k m t p : ℕ) (hp : 2 ≤ p) (x : OrderedSeq 2 k m) (j : Fin t) : Fin p :=
  have : NeZero p := ⟨by omega⟩
  ⟨(∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val * (finVT (seqRow x i) : ZMod p)).val,
    ZMod.val_lt _⟩

/-- **Construction 5.1** (`construction_t1cdcc`): marker-based systematic encoding map
$\varphi_2^D : \Phi_{2,k}^m \to \Phi_{2,k}^n$ where $n = m + t(\lceil \log_{k+1}(p) \rceil + 2)$. -/
noncomputable def phiTwoD (k m t p : ℕ) (hk : 1 ≤ k) (hp : 2 ≤ p) :
    OrderedSeq 2 k m → OrderedSeq 2 k (markerCodeLen (k + 1) m t p) :=
  markerEncode 2 k m t p (k + 1) (by decide) (by omega) (phiTwoDEquiv k) (phiTwoDSyn k m t p hp)

/-- The explicit marker-based systematic code $\mathcal{C}_2^D = \mathrm{im}(\varphi_2^D)$. -/
noncomputable def codePhiTwoD (k m t p : ℕ) (hk : 1 ≤ k) (hp : 2 ≤ p) :
    Finset (OrderedSeq 2 k (markerCodeLen (k + 1) m t p)) :=
  Finset.univ.image (phiTwoD k m t p hk hp)

theorem phiTwoD_injective {k m t p : ℕ} (hk : 1 ≤ k) (hp : 2 ≤ p) :
    Function.Injective (phiTwoD k m t p hk hp) :=
  markerEncode_injective (by decide) (by omega) (phiTwoDEquiv k) (phiTwoDSyn k m t p hp)

/-- **Theorem 5.3** (`thm_t1cdcc2`, error correction): for $2 \le t \le k$, $m \ge f(k, t)$, and
prime $p > m$, `codePhiTwoD k m t p (by omega) hp.two_le` is a $t$-$(1, \dots, 1)$-CDCC. -/
theorem isTChannelDelCDCC_codePhiTwoD {k m t p : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hm : subvanBound k t ≤ m) (hp : p.Prime) (hpm : m < p) :
    IsTChannelDelCDCC (fun _ : Fin t ↦ 1) (codePhiTwoD k m t p (by omega) hp.two_le) := by
  have hk_bound : k ≤ subvanBound k t := le_subvanBound_self ht htk
  have hm1 : 1 ≤ m := by omega
  have hpf : subvanBound k t < p := lt_of_le_of_lt hm hpm
  let rowSyn : (Fin m → Fin 2) → ZMod p := fun u ↦ (finVT u : ZMod p)
  have hrec : ∀ (u₁ u₂ : Fin m → Fin 2), rowSyn u₁ = rowSyn u₂ →
      ∀ (d₁ d₂ : Fin m), TauCeti.deleteAt u₁ d₁ = TauCeti.deleteAt u₂ d₂ → u₁ = u₂ :=
    fun u₁ u₂ hsyn d₁ d₂ hdel ↦ vt_single_deletion_unique_mod hm1 hpm hsyn hdel
  have hmain := isTChannelDelCDCC_markerEncode_of_vandermonde (q := 2) (k := k) (m := m) (t := t)
    (p := p) (Q := k + 1) (by decide) htk ht hm1 hp hpf (by omega) (phiTwoDEquiv k) rowSyn hrec
  have hsyn_eq : phiTwoDSyn k m t p hp.two_le =
      fun x j ↦
        have : Fact p.Prime := ⟨hp⟩
        ⟨(∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val * rowSyn (seqRow x i)).val,
          ZMod.val_lt _⟩ :=
    funext fun _ ↦ funext fun _ ↦ Fin.ext rfl
  change IsTChannelDelCDCC (fun _ : Fin t ↦ 1)
    (Finset.univ.image (markerEncode 2 k m t p (k + 1) (by decide) (by omega)
      (phiTwoDEquiv k) (phiTwoDSyn k m t p hp.two_le)))
  rw [hsyn_eq]
  exact hmain

/-- **Theorem 5.3** (`thm_t1cdcc2`, redundancy): `codePhiTwoD k m t p` has exact redundancy
$2t + t \lceil \log_{k+1}(p) \rceil$. -/
theorem codeRedundancy_codePhiTwoD {k m t p : ℕ} (hk : 1 ≤ k) (hp : 2 ≤ p) :
    codeRedundancy 2 k (markerCodeLen (k + 1) m t p) (codePhiTwoD k m t p hk hp) =
      2 * (t : ℝ) + (t : ℝ) * (Nat.ceil (Real.logb (k + 1 : ℝ) (p : ℝ)) : ℝ) := by
  have h := codeRedundancy_image_markerEncode (q := 2) (k := k) (m := m) (t := t) (p := p)
    (Q := k + 1) (by decide) (by omega) (alphabetSize_two k)
    (phiTwoDEquiv k) (phiTwoDSyn k m t p hp) hp
  push_cast at h
  exact h

end Construction51

end Papers.arxiv_2602_16406
