module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Ryabko, "Error correction methods
   based on two-faced processes", arXiv:2601.06447 (v1), https://arxiv.org/abs/2601.06447.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06447.TwoFacedProcess

/-!
# Two-Faced Transformations $\phi_{l,w}$ and $\psi_{l,w}$, Definition 1, and Theorem 1

This module formalizes Section 2.B of Boris Ryabko, *"Error correction methods based on two-faced
processes"* (`arXiv:2601.06447v1`):

1. **Two-faced transformations $\phi_{l,w}$ and $\psi_{l,w}$** (`phi`, `psi`, `phiEquiv`):
   Formalizes eqs. (7) and (8), verifies the concrete 10-bit examples of Section 2.B, and proves
   mutual inversion $\psi_{l,w}(\phi_{l,w}(x)) = x$ and $\phi_{l,w}(\psi_{l,w}(v)) = v$.
2. **Subword window restriction, single-flip complementation, and error propagation**:
   Proves that applying $\psi_{l, v_{i-l}\dots v_{i-1}}$ to the $(l+1)$-subword
   $(v_i, \dots, v_{i+l})$ recovers $(\psi_{l,w}(v)_i, \dots, \psi_{l,w}(v)_{i+l})$, that flipping
   the leading symbol of an $(l+1)$-letter word complements all $l + 1$ output bits of
   $\psi_{l,w}$, and that
   $d_H(\psi_{l,w}(v'), \psi_{l,w}(v)) \le (l + 1) \, d_H(v', v)$.
3. **Definition 1 ($\nu_\tau^{l,w}(v)$) and Theorem 1** (`nuCount`, `thm1_phi_twoFaced_cond_prob`,
   `thm1_phi_twoFaced_prob`, `twoFacedWordProb_eq_uniform_of_le`):
   Formalizes $\nu_\tau^{l,w}(v)$, proves Theorem 1 (that $\phi_{l,w}(x)$ for uniform $w$ and
   $x \sim B(p)^n$ follows the two-faced process distribution $T_l$ of order $l$ and parameter $p$),
   and proves the uniform $2^{-r}$ marginal property for words of length $r \le l$.
-/

@[expose] public section

namespace Papers.arxiv_2601_06447

open Finset
open scoped BigOperators

/-! ### Section 2.B: Two-Faced Transformations $\phi_{l,w}$ and $\psi_{l,w}$ -/

/-- The decoding transformation $\psi_{l,w} : \{0, 1\}^n \to \{0, 1\}^n$ defined by eq. (8)
(Section 2.B, lines 221–223):
$u_{i+1} = v_{i+1}$ if $\sum_{j=i-l+1}^i v_j$ is even, and $\overline{v}_{i+1}$ if odd. -/
def psi {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) (i : Fin n) : Bool :=
  if Even (windowOnesSum w v i) then v i else !(v i)

/-- Primitive structural-recursion prefix builder for $\phi_{l,w}(x)$: at stage $t \in \mathbb{N}$,
`phiPrefix w x t` has computed positions $0, \dots, l + t - 1$ of the extended sequence
$(w, \phi_{l,w}(x))$ (eq. (7), lines 210–220). -/
def phiPrefix {l n : ℕ} (w : Fin l → Bool) (x : Fin n → Bool) : ℕ → ℕ → Bool
  | 0, k => if h : k < l then w ⟨k, h⟩ else false
  | t + 1, k =>
      if k < l + t then phiPrefix w x t k
      else if k = l + t then
        if h : t < n then
          let s := ∑ j : Fin l, if phiPrefix w x t (t + j.1) then 1 else 0
          if Even s then x ⟨t, h⟩ else !(x ⟨t, h⟩)
        else false
      else false

private lemma phiPrefix_stable {l n : ℕ} (w : Fin l → Bool) (x : Fin n → Bool) :
    ∀ {t₁ t₂ k : ℕ}, k < l + t₁ → t₁ ≤ t₂ →
      phiPrefix w x t₂ k = phiPrefix w x t₁ k := by
  intro t₁ t₂ k hk hle
  induction t₂ with
  | zero =>
    have : t₁ = 0 := by omega
    subst this
    rfl
  | succ t₂ ih =>
    rcases Nat.of_le_succ hle with hle' | rfl
    · have hk2 : k < l + t₂ := by omega
      simp [phiPrefix, hk2, ih hle']
    · rfl

private lemma phiPrefix_lt_l {l n : ℕ} (w : Fin l → Bool) (x : Fin n → Bool)
    (t : ℕ) {k : ℕ} (hk : k < l) :
    phiPrefix w x t k = w ⟨k, hk⟩ := by
  rw [phiPrefix_stable w x (t₁ := 0) (by omega) (Nat.zero_le t)]
  simp [phiPrefix, hk]

private lemma phiPrefix_ge_add {l n : ℕ} (w : Fin l → Bool) (x : Fin n → Bool)
    (t : ℕ) {k : ℕ} (hk : l + t ≤ k) :
    phiPrefix w x t k = false := by
  induction t with
  | zero =>
    have hnot : ¬(k < l) := by omega
    simp [phiPrefix, hnot]
  | succ t _ =>
    have hnot1 : ¬(k < l + t) := by omega
    have hnot2 : ¬(k = l + t) := by omega
    simp [phiPrefix, hnot1, hnot2]

/-- The encoding transformation $\phi_{l,w} : \{0, 1\}^n \to \{0, 1\}^n$ defined by eq. (7)
(Section 2.B, lines 210–220). -/
def phi {l n : ℕ} (w : Fin l → Bool) (x : Fin n → Bool) (i : Fin n) : Bool :=
  phiPrefix w x n (l + i.1)

lemma extendWithPrefix_phi {l n : ℕ} (w : Fin l → Bool) (x : Fin n → Bool) (k : ℕ) :
    extendWithPrefix w (phi w x) k = phiPrefix w x n k := by
  unfold phi
  rw [extendWithPrefix_def]
  split_ifs with h h'
  · exact (phiPrefix_lt_l w x n h).symm
  · have hk : l + (k - l) = k := by omega
    rw [hk]
  · exact (phiPrefix_ge_add w x n (by omega)).symm

/-- Recursive equation (7) for $\phi_{l,w}(x)$ (Section 2.B, lines 211–219). -/
theorem phi_apply {l n : ℕ} (w : Fin l → Bool) (x : Fin n → Bool) (i : Fin n) :
    phi w x i = if Even (windowOnesSum w (phi w x) i) then x i else !(x i) := by
  change phiPrefix w x n (l + i.1) =
    if Even (windowOnesSum w (phi w x) i) then x i else !(x i)
  rw [phiPrefix_stable w x (t₁ := i.1 + 1) (by omega) (by omega)]
  unfold phiPrefix
  have hnot : ¬(l + i.1 < l + i.1) := by omega
  simp only [hnot, ↓reduceIte, i.2, ↓reduceDIte]
  have hsum :
      (∑ j : Fin l, if phiPrefix w x i.1 (i.1 + j.1) then 1 else 0) =
        windowOnesSum w (phi w x) i := by
    rw [windowOnesSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [extendWithPrefix_phi, phiPrefix_stable w x (t₁ := i.1) (t₂ := n) (by omega) (by omega)]
  rw [hsum]

/-- Fundamental inversion identity $\psi_{l,w}(\phi_{l,w}(x)) = x$ (Section 2.B, line 228). -/
@[simp]
theorem psi_phi {l n : ℕ} (w : Fin l → Bool) (x : Fin n → Bool) :
    psi w (phi w x) = x := by
  ext i
  unfold psi
  rw [phi_apply]
  split_ifs <;> simp

private lemma extendWithPrefix_phi_psi {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) :
    ∀ k : ℕ, extendWithPrefix w (phi w (psi w v)) k = extendWithPrefix w v k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < l
    · simp [hk]
    · by_cases hkn : k - l < n
      · let i : Fin n := ⟨k - l, hkn⟩
        have hkeq : k = l + i.1 := by dsimp [i]; omega
        rw [hkeq, extendWithPrefix_add, extendWithPrefix_add, phi_apply]
        have hwin : windowOnesSum w (phi w (psi w v)) i = windowOnesSum w v i := by
          rw [windowOnesSum_def, windowOnesSum_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ih (i.1 + j.1) (by omega)]
        rw [hwin]
        unfold psi
        split_ifs <;> simp
      · rw [extendWithPrefix_def, extendWithPrefix_def]
        simp [hk, hkn]

/-- Dual inversion identity $\phi_{l,w}(\psi_{l,w}(v)) = v$. -/
@[simp]
theorem phi_psi {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) :
    phi w (psi w v) = v := by
  ext i
  have h := extendWithPrefix_phi_psi w v (l + i.1)
  simpa using h

/-- The two-faced transformation $\phi_{l,w}$ packaged as an explicit bijection on $\{0, 1\}^n$ with
inverse $\psi_{l,w}$. -/
def phiEquiv {l n : ℕ} (w : Fin l → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := phi w
  invFun := psi w
  left_inv := psi_phi w
  right_inv := phi_psi w

@[simp]
lemma phiEquiv_apply {l n : ℕ} (w : Fin l → Bool) (x : Fin n → Bool) :
    phiEquiv w x = phi w x := rfl

@[simp]
lemma phiEquiv_symm_apply {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) :
    (phiEquiv w).symm v = psi w v := rfl

/-! ### Section 2.B Concrete 10-Bit Examples (lines 224–226) -/

/-- The 10-bit example input sequence $x = 0000100000$ from Section 2.B (line 224) and
Section 3.A (lines 304, 324). -/
def exampleWordX : Fin 10 → Bool :=
  ![false, false, false, false, true, false, false, false, false, false]

/-- The 10-bit encoded sequence $\phi_{1,0}(x) = 0000111111$ (lines 140, 224, 306). -/
def exampleWordPhi1 : Fin 10 → Bool :=
  ![false, false, false, false, true, true, true, true, true, true]

/-- The 10-bit encoded sequence $\phi_{2,00}(x) = 0000110110$ (lines 144, 225, 324). -/
def exampleWordPhi2 : Fin 10 → Bool :=
  ![false, false, false, false, true, true, false, true, true, false]

/-- Verification of all four concrete examples on lines 224–226:
$\phi_{1,0}(0000100000) = 0000111111$, $\phi_{2,00}(0000100000) = 0000110110$,
$\psi_{1,0}(0000111111) = 0000100000$, and $\psi_{2,00}(0000110110) = 0000100000$. -/
theorem section2B_examples :
    phi ![false] exampleWordX = exampleWordPhi1 ∧
    phi ![false, false] exampleWordX = exampleWordPhi2 ∧
    psi ![false] exampleWordPhi1 = exampleWordX ∧
    psi ![false, false] exampleWordPhi2 = exampleWordX := by
  decide

/-! ### Subword Restriction, Single-Flip Complementation, and Error Propagation of $\psi_{l,w}$ -/

/-- Subword $(v_i, v_{i+1}, \dots, v_{i+l}) \in \{0, 1\}^{l+1}$ starting at position $i$
(for $i + l < n$). -/
def subwordWindow {l n : ℕ} (v : Fin n → Bool) (i : ℕ) (hi : i + l < n) :
    Fin (l + 1) → Bool :=
  fun k ↦ v ⟨i + k.1, by omega⟩

lemma subwordWindow_def {l n : ℕ} (v : Fin n → Bool) (i : ℕ) (hi : i + l < n) (k : Fin (l + 1)) :
    subwordWindow v i hi k = v ⟨i + k.1, by omega⟩ := rfl

lemma extendWithPrefix_historyWindow_subwordWindow {l n : ℕ} (w : Fin l → Bool)
    (v : Fin n → Bool) (i : ℕ) (hi : i + l < n) (m : ℕ) (hm : m < l + (l + 1)) :
    extendWithPrefix (historyWindow w v ⟨i, by omega⟩) (subwordWindow v i hi) m =
      extendWithPrefix w v (i + m) := by
  by_cases hml : m < l
  · simp [hml, historyWindow_def]
  · have hsub : m - l < l + 1 := by omega
    rw [extendWithPrefix_def, extendWithPrefix_def]
    simp only [hml, ↓reduceDIte, hsub, subwordWindow_def]
    have hnot : ¬(i + m < l) := by omega
    have hsub2 : i + m - l = i + (m - l) := by omega
    have hlt2 : i + (m - l) < n := by omega
    simp [hnot, hsub2, hlt2]

/-- Applying $\psi_{l, v_{i-l}\dots v_{i-1}}$ to the subword $(v_i, \dots, v_{i+l})$ produces the
exact subword $(\psi_{l,w}(v)_i, \dots, \psi_{l,w}(v)_{i+l}) = (x_i, \dots, x_{i+l})$. -/
theorem psi_subwordWindow {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool)
    (i : ℕ) (hi : i + l < n) (k : Fin (l + 1)) :
    psi (historyWindow w v ⟨i, by omega⟩) (subwordWindow v i hi) k =
      psi w v ⟨i + k.1, by omega⟩ := by
  unfold psi
  rw [windowOnesSum_def, windowOnesSum_def]
  have hsum :
      (∑ j : Fin l,
        if extendWithPrefix (historyWindow w v ⟨i, by omega⟩) (subwordWindow v i hi) (k.1 + j.1)
        then 1 else 0) =
      (∑ j : Fin l, if extendWithPrefix w v (i + k.1 + j.1) then 1 else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [extendWithPrefix_historyWindow_subwordWindow w v i hi (k.1 + j.1) (by omega)]
    ring_nf
  rw [hsum]
  rfl

/-- Flip the leading symbol (index `0`) of an $(l+1)$-bit word $u \in \{0, 1\}^{l+1}$. -/
def flipFirstBit {l : ℕ} (u : Fin (l + 1) → Bool) : Fin (l + 1) → Bool :=
  fun k ↦ if k.1 = 0 then !(u k) else u k

lemma flipFirstBit_def {l : ℕ} (u : Fin (l + 1) → Bool) (k : Fin (l + 1)) :
    flipFirstBit u k = if k.1 = 0 then !(u k) else u k := rfl

/-- **Single-flip window complementation**: flipping the leading bit $u_0$ of an $(l+1)$-bit word
$u = (u_0, u_1, \dots, u_l)$ complements EVERY one of the $l + 1$ output bits of
$\psi_{l,w}(u)$. -/
theorem psi_flipFirstBit {l : ℕ} (w : Fin l → Bool) (u : Fin (l + 1) → Bool) (k : Fin (l + 1)) :
    psi w (flipFirstBit u) k = !(psi w u k) := by
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · have hwin : windowOnesSum w (flipFirstBit u) k = windowOnesSum w u k := by
      rw [windowOnesSum_def, windowOnesSum_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : k.1 + j.1 < l := by omega
      simp [hj]
    unfold psi
    rw [hwin]
    simp only [flipFirstBit, hk0, ↓reduceIte]
    split_ifs <;> simp
  · have hkl : k.1 ≤ l := by omega
    let j₀ : Fin l := ⟨l - k.1, by omega⟩
    have hj₀_eq : k.1 + j₀.1 = l := by
      dsimp [j₀]
      omega
    have hother : ∀ j : Fin l, j ≠ j₀ →
        extendWithPrefix w (flipFirstBit u) (k.1 + j.1) =
          extendWithPrefix w u (k.1 + j.1) := by
      intro j hj
      have hne : k.1 + j.1 ≠ l := by
        intro heq
        apply hj
        ext
        dsimp [j₀]
        omega
      by_cases hlt : k.1 + j.1 < l
      · simp [hlt]
      · have hsub : k.1 + j.1 - l < l + 1 := by omega
        have hpos : k.1 + j.1 - l ≠ 0 := by omega
        rw [extendWithPrefix_def, extendWithPrefix_def]
        simp [hlt, hsub, flipFirstBit, hpos]
    have hj₀_val :
        extendWithPrefix w (flipFirstBit u) (k.1 + j₀.1) =
          !(extendWithPrefix w u (k.1 + j₀.1)) := by
      rw [hj₀_eq, extendWithPrefix_def, extendWithPrefix_def]
      simp [flipFirstBit]
    have hparity :
        Even (windowOnesSum w (flipFirstBit u) k) ↔ ¬Even (windowOnesSum w u k) := by
      rw [windowOnesSum_def, windowOnesSum_def]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hrest :
          (∑ j ∈ Finset.univ.erase j₀,
            if extendWithPrefix w (flipFirstBit u) (k.1 + j.1) then 1 else 0) =
          (∑ j ∈ Finset.univ.erase j₀,
            if extendWithPrefix w u (k.1 + j.1) then 1 else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hother j (Finset.ne_of_mem_erase hj)]
      rw [hrest, hj₀_val]
      set S := ∑ j ∈ Finset.univ.erase j₀, if extendWithPrefix w u (k.1 + j.1) then 1 else 0
      cases extendWithPrefix w u (k.1 + j₀.1) <;>
        simp [add_comm (1 : ℕ) S, Nat.even_add_one]
    unfold psi
    have hfk : flipFirstBit u k = u k := by
      have hk_ne : k.1 ≠ 0 := by omega
      simp [flipFirstBit, hk_ne]
    rw [hfk]
    by_cases he : Even (windowOnesSum w u k)
    · have hnot : ¬Even (windowOnesSum w (flipFirstBit u) k) := by
        rw [hparity]
        exact not_not.mpr he
      simp [he, hnot]
    · have he' : Even (windowOnesSum w (flipFirstBit u) k) := hparity.mpr he
      simp [he, he']

/-- Locality of $\psi_{l,w}$ outside the $(l+1)$-window $\{i, i+1, \dots, i+l\}$: if two words
$v', v \in \{0, 1\}^n$ differ only at a single coordinate $i \in \text{Fin } n$, then
$\psi_{l,w}(v')_k = \psi_{l,w}(v)_k$ for every $k \in \text{Fin } n$ with $k < i$ or $i + l < k$. -/
theorem psi_eq_of_eq_outside_window {l n : ℕ} (w : Fin l → Bool) (v' v : Fin n → Bool)
    (i k : Fin n) (hdiff : ∀ m : Fin n, m ≠ i → v' m = v m)
    (hout : k.1 < i.1 ∨ i.1 + l < k.1) :
    psi w v' k = psi w v k := by
  have hk_ne : k ≠ i := by
    intro h
    subst h
    omega
  have hwin : windowOnesSum w v' k = windowOnesSum w v k := by
    rw [windowOnesSum_def, windowOnesSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hext : extendWithPrefix w v' (k.1 + j.1) = extendWithPrefix w v (k.1 + j.1) := by
      rw [extendWithPrefix_def, extendWithPrefix_def]
      split_ifs with h1 h2
      · rfl
      · have hne : (⟨k.1 + j.1 - l, h2⟩ : Fin n) ≠ i := by
          intro heq
          have : k.1 + j.1 - l = i.1 := congrArg Fin.val heq
          omega
        exact hdiff _ hne
      · rfl
    rw [hext]
  unfold psi
  rw [hwin, hdiff k hk_ne]

/-- **Single-coordinate error propagation bound**: if $v', v \in \{0, 1\}^n$ differ in at most one
coordinate $i \in \text{Fin } n$, then $\psi_{l,w}(v')$ and $\psi_{l,w}(v)$ differ in at most
$l + 1$ coordinates (namely a subset of $\{i, i+1, \dots, \min(i+l, n-1)\}$). -/
theorem hammingDist_psi_le_of_single_update {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool)
    (i : Fin n) (b : Bool) :
    hammingDist (psi w (Function.update v i b)) (psi w v) ≤ l + 1 := by
  unfold hammingDist
  let W : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ i.1 ≤ k.1 ∧ k.1 ≤ i.1 + l
  have hsub : (Finset.univ.filter fun k : Fin n ↦
      psi w (Function.update v i b) k ≠ psi w v k) ⊆ W := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, W] at hk ⊢
    by_contra hnot
    have hout : k.1 < i.1 ∨ i.1 + l < k.1 := by omega
    have heq := psi_eq_of_eq_outside_window w (Function.update v i b) v i k
      (fun m hm ↦ Function.update_of_ne hm b v) hout
    exact hk heq
  refine (Finset.card_le_card hsub).trans ?_
  let f : Fin (l + 1) → Fin n := fun d ↦
    if h : i.1 + d.1 < n then ⟨i.1 + d.1, h⟩ else i
  have hW_sub : W ⊆ Finset.univ.image f := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, W] at hk
    rw [Finset.mem_image]
    refine ⟨⟨k.1 - i.1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp [f]
    have h1 : i.1 + (k.1 - i.1) = k.1 := by omega
    simp [h1, k.2]
  calc
    W.card ≤ (Finset.univ.image f).card := Finset.card_le_card hW_sub
    _ ≤ (Finset.univ : Finset (Fin (l + 1))).card := Finset.card_image_le
    _ = l + 1 := by simp

/-- **General error propagation bound for $\psi_{l,w}$** (used in the proofs of Theorems 2 and 3,
Section 3.A line 354 and Section 3.B line 407):
for any $v', v \in \{0, 1\}^n$,
$d_H(\psi_{l,w}(v'), \psi_{l,w}(v)) \le (l + 1) \, d_H(v', v)$. -/
theorem hammingDist_psi_le {l n : ℕ} (w : Fin l → Bool) (v' v : Fin n → Bool) :
    hammingDist (psi w v') (psi w v) ≤ (l + 1) * hammingDist v' v := by
  have hgen : ∀ (d : ℕ) (u : Fin n → Bool), hammingDist u v = d →
      hammingDist (psi w u) (psi w v) ≤ (l + 1) * d := by
    intro d
    induction d with
    | zero =>
      intro u hu
      rw [hammingDist_eq_zero] at hu
      subst hu
      simp
    | succ d ih =>
      intro u hu
      have hne : u ≠ v := by
        intro h
        rw [h, hammingDist_self] at hu
        exact Nat.succ_ne_zero d hu.symm
      obtain ⟨i, hi⟩ : ∃ i : Fin n, u i ≠ v i := Function.ne_iff.mp hne
      let u' : Fin n → Bool := Function.update u i (v i)
      have hu_eq : u = Function.update u' i (u i) := by
        ext m
        by_cases hm : m = i
        · subst hm; simp [u']
        · simp [u', hm]
      have hdist_u' : hammingDist u' v = d := by
        have hfilter : (Finset.univ.filter fun m : Fin n ↦ u m ≠ v m) =
            insert i (Finset.univ.filter fun m : Fin n ↦ u' m ≠ v m) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hm : m = i
          · subst hm; simp [hi]
          · simp [u', hm]
        have hi_notMem : i ∉ Finset.univ.filter (fun m : Fin n ↦ u' m ≠ v m) := by
          simp [u']
        unfold hammingDist at hu ⊢
        rw [hfilter, Finset.card_insert_of_notMem hi_notMem] at hu
        omega
      calc
        hammingDist (psi w u) (psi w v) ≤
            hammingDist (psi w u) (psi w u') + hammingDist (psi w u') (psi w v) :=
          hammingDist_triangle (psi w u) (psi w u') (psi w v)
        _ ≤ (l + 1) + (l + 1) * d := by
          gcongr
          · rw [hu_eq]
            exact hammingDist_psi_le_of_single_update w u' i (u i)
          · exact ih u' hdist_u'
        _ = (l + 1) * (d + 1) := by ring
  exact hgen (hammingDist v' v) v' rfl

/-- Pointwise indicator sum form of the Hamming distance between $u, v \in \{0, 1\}^n$. -/
lemma hammingDist_eq_sum_ite {n : ℕ} (u v : Fin n → Bool) :
    (hammingDist u v : ℝ) = ∑ i : Fin n, if u i ≠ v i then (1 : ℝ) else 0 := by
  unfold hammingDist
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-! ### Section 2.B Definition 1 and Theorem 1 -/

/-- **Definition 1** (Section 2.B, lines 231–234): $\nu_\tau^{l,w}(v)$ is the number of occurrences
of the letter $\tau \in \{0, 1\}$ in the decoded word $\psi_{l,w}(v)$. -/
def nuCount {l m : ℕ} (τ : Bool) (w : Fin l → Bool) (v : Fin m → Bool) : ℕ :=
  countBit τ (psi w v)

lemma nuCount_def {l m : ℕ} (τ : Bool) (w : Fin l → Bool) (v : Fin m → Bool) :
    nuCount τ w v = countBit τ (psi w v) := rfl

/-- Complementation law for $\nu_0^{l,w}$ on a window of length $l + 1$: flipping the leading bit of
$u \in \{0, 1\}^{l+1}$ complements $\psi_{l,w}(u)$ and therefore replaces $\nu_0^{l,w}(u)$ by
$(l + 1) - \nu_0^{l,w}(u)$. -/
theorem nuCount_false_flipFirstBit {l : ℕ} (w : Fin l → Bool) (u : Fin (l + 1) → Bool) :
    nuCount false w (flipFirstBit u) = (l + 1) - nuCount false w u := by
  unfold nuCount
  have hpsi : psi w (flipFirstBit u) = fun k ↦ !(psi w u k) := by
    ext k
    exact psi_flipFirstBit w u k
  rw [hpsi, countBit_not]
  change countBit true (psi w u) = (l + 1) - countBit false (psi w u)
  have hsum := countBit_false_add_countBit_true (psi w u)
  omega

/-- **Theorem 1 (Conditional Form)** (Section 2.B, lines 237–240):
For every fixed initial history $w \in \{0, 1\}^l$ and every sequence $v \in \{0, 1\}^n$, the
probability that $\phi_{l,w}(x) = v$ when $x \sim B(p)^n$ equals the conditional two-faced Markov
chain probability `twoFacedCondWordProb p w v` determined by transition matrix $T_l$. -/
theorem thm1_phi_twoFaced_cond_prob {l n : ℕ} (p : ℝ) (w : Fin l → Bool) (v : Fin n → Bool) :
    (∑ x : Fin n → Bool, if phi w x = v then bernoulliWordProb p x else 0) =
      twoFacedCondWordProb p w v := by
  have hiff : ∀ x : Fin n → Bool, phi w x = v ↔ x = psi w v := fun x ↦
    ⟨fun h ↦ by rw [← h, psi_phi], fun h ↦ by rw [h, phi_psi]⟩
  simp_rw [hiff]
  rw [Finset.sum_ite_eq' Finset.univ (psi w v) (bernoulliWordProb p)]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [bernoulliWordProb_def, twoFacedCondWordProb_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [twoFacedStepProb_eq_bernoulliBitProb, onesSum_historyWindow]
  rfl

/-- **Theorem 1 (Joint Stationary Form)** (Section 2.B, lines 237–240):
Let $l > 0$ be an integer, $w \in \{0, 1\}^l$ be a uniformly distributed binary word of $l$ letters,
and $x = x_1 \dots x_n$ be generated according to a Bernoulli process $B(p)^n$. Then the
distribution of $\phi_{l,w}(x)$ coincides with the distribution `twoFacedWordProb l p` of the
two-faced process $T_l$ of order $l$ with transition matrix $T_l$ and probability $p$. -/
theorem thm1_phi_twoFaced_prob {l n : ℕ} (p : ℝ) (v : Fin n → Bool) :
    (2 : ℝ) ^ (-(l : ℤ)) *
        (∑ w : Fin l → Bool, ∑ x : Fin n → Bool,
          if phi w x = v then bernoulliWordProb p x else 0) =
      twoFacedWordProb l p v := by
  rw [twoFacedWordProb_def]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  exact thm1_phi_twoFaced_cond_prob p w v

/-- For a fixed target sequence $v \in \{0, 1\}^r$ of length $r \le l$ and fixed initial history
suffix $w_{\text{rest}} \in \{0, 1\}^{l-r}$, the map $w_{\text{pref}} \in \{0, 1\}^r \mapsto
\psi_{l, (w_{\text{pref}}, w_{\text{rest}})}(v) \in \{0, 1\}^r$ is a bijection. -/
theorem psi_prefix_bijective {l r : ℕ} (hr : r ≤ l) (v : Fin r → Bool)
    (wRest : Fin (l - r) → Bool) :
    Function.Bijective (fun wPref : Fin r → Bool ↦
      psi (fun j : Fin l ↦ if h : j.1 < r then wPref ⟨j.1, h⟩ else wRest ⟨j.1 - r, by omega⟩)
        v) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro w₁ w₂ heq
  by_contra hne
  have hex : ∃ i : Fin r, w₁ i ≠ w₂ i := Function.ne_iff.mp hne
  let S : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ w₁ i ≠ w₂ i
  have hS : S.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin r := S.max' hS
  have hi₀_ne : w₁ i₀ ≠ w₂ i₀ := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hi₀_max : ∀ i : Fin r, i₀ < i → w₁ i = w₂ i := by
    intro i hi
    by_contra hne'
    have hle := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩)
    exact not_le_of_gt hi hle
  have hl_pos : 0 < l := by
    have := i₀.2
    omega
  let mkW (wP : Fin r → Bool) : Fin l → Bool :=
    fun j ↦ if h : j.1 < r then wP ⟨j.1, h⟩ else wRest ⟨j.1 - r, by omega⟩
  have hpsi_i₀ : psi (mkW w₁) v i₀ = psi (mkW w₂) v i₀ := congrFun heq i₀
  have hparity_diff :
      Even (windowOnesSum (mkW w₁) v i₀) ↔ ¬Even (windowOnesSum (mkW w₂) v i₀) := by
    rw [windowOnesSum_def, windowOnesSum_def]
    let j₀ : Fin l := ⟨0, hl_pos⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hrest :
        (∑ j ∈ Finset.univ.erase j₀,
          if extendWithPrefix (mkW w₁) v (i₀.1 + j.1) then 1 else 0) =
        (∑ j ∈ Finset.univ.erase j₀,
          if extendWithPrefix (mkW w₂) v (i₀.1 + j.1) then 1 else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_pos : 0 < j.1 := by
        have hne_j₀ : j ≠ j₀ := Finset.ne_of_mem_erase hj
        by_contra h0
        apply hne_j₀
        ext
        dsimp [j₀]
        omega
      have hext :
          extendWithPrefix (mkW w₁) v (i₀.1 + j.1) =
            extendWithPrefix (mkW w₂) v (i₀.1 + j.1) := by
        by_cases hlt : i₀.1 + j.1 < l
        · simp only [extendWithPrefix_lt _ _ hlt, mkW]
          split_ifs with hlt_r
          · have h_gt : i₀ < (⟨i₀.1 + j.1, hlt_r⟩ : Fin r) := by
              change i₀.1 < i₀.1 + j.1
              omega
            exact hi₀_max _ h_gt
          · rfl
        · rw [extendWithPrefix_def, extendWithPrefix_def]
          simp [hlt]
      rw [hext]
    have hj₀_val :
        extendWithPrefix (mkW w₁) v (i₀.1 + j₀.1) =
          !(extendWithPrefix (mkW w₂) v (i₀.1 + j₀.1)) := by
      have hi₀_lt_l : i₀.1 + j₀.1 < l := by
        have := i₀.2
        dsimp [j₀]
        omega
      have hi₀_lt_r : i₀.1 + j₀.1 < r := by
        have := i₀.2
        dsimp [j₀]
        omega
      simp only [extendWithPrefix_lt _ _ hi₀_lt_l, mkW, hi₀_lt_r, ↓reduceDIte]
      have hidx : (⟨i₀.1 + j₀.1, hi₀_lt_r⟩ : Fin r) = i₀ := by ext; rfl
      rw [hidx]
      revert hi₀_ne
      cases w₁ i₀ <;> cases w₂ i₀ <;> simp
    rw [hrest, hj₀_val]
    set T := ∑ j ∈ Finset.univ.erase j₀,
      if extendWithPrefix (mkW w₂) v (i₀.1 + j.1) then 1 else 0
    cases extendWithPrefix (mkW w₂) v (i₀.1 + j₀.1) <;>
      simp [add_comm (1 : ℕ) T, Nat.even_add_one]
  unfold psi at hpsi_i₀
  by_cases he : Even (windowOnesSum (mkW w₂) v i₀)
  · have hnot : ¬Even (windowOnesSum (mkW w₁) v i₀) := by
      rw [hparity_diff]
      exact not_not.mpr he
    simp [he, hnot] at hpsi_i₀
  · have he₁ : Even (windowOnesSum (mkW w₁) v i₀) := hparity_diff.mpr he
    simp [he, he₁] at hpsi_i₀

/-- **Uniform short-window property of two-faced processes** (Section 2.A, line 203):
In a two-faced process of memory $l$ with any parameter $p \in \mathbb{R}$, for any $r \le l$ and
any word $g \in \{0, 1\}^r$ of length $r$, the probability of generating $g$ is exactly $2^{-r}$,
independently of $p$. -/
theorem twoFacedWordProb_eq_uniform_of_le {l r : ℕ} (hr : r ≤ l) (p : ℝ) (g : Fin r → Bool) :
    twoFacedWordProb l p g = (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [twoFacedWordProb_def]
  have hcond : ∀ w : Fin l → Bool, twoFacedCondWordProb p w g = bernoulliWordProb p (psi w g) := by
    intro w
    rw [bernoulliWordProb_def, twoFacedCondWordProb_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [twoFacedStepProb_eq_bernoulliBitProb, onesSum_historyWindow]
    rfl
  simp_rw [hcond]
  let splitEquiv : (Fin r → Bool) × (Fin (l - r) → Bool) ≃ (Fin l → Bool) :=
    { toFun := fun ⟨wP, wR⟩ j ↦ if h : j.1 < r then wP ⟨j.1, h⟩ else wR ⟨j.1 - r, by omega⟩
      invFun := fun w ↦ (fun i ↦ w ⟨i.1, by omega⟩, fun k ↦ w ⟨r + k.1, by omega⟩)
      left_inv := fun ⟨wP, wR⟩ ↦ by
        ext i
        · simp [i.2]
        · have hnot : ¬(r + i.1 < r) := by omega
          have hsub : r + i.1 - r = i.1 := by omega
          simp [hnot, hsub]
      right_inv := fun w ↦ by
        ext j
        by_cases hj : j.1 < r
        · simp [hj]
        · have hadd : r + (j.1 - r) = j.1 := by omega
          simp [hj, hadd] }
  rw [← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type_right]
  have hinner : ∀ wR : Fin (l - r) → Bool,
      (∑ wP : Fin r → Bool, bernoulliWordProb p (psi (splitEquiv (wP, wR)) g)) = 1 := by
    intro wR
    calc
      (∑ wP : Fin r → Bool, bernoulliWordProb p (psi (splitEquiv (wP, wR)) g)) =
          ∑ x : Fin r → Bool, bernoulliWordProb p x :=
        Fintype.sum_bijective _ (psi_prefix_bijective hr g wR) _ _ (fun _ ↦ rfl)
      _ = 1 := sum_bernoulliWordProb r p
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

end Papers.arxiv_2601_06447
