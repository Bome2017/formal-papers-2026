module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Paul Huber, Guillaume
   Lagarde, Akka Zemmari, "The k-bit Sensitivity of LZ77", arXiv:2602.19649,
   https://arxiv.org/abs/2602.19649. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19649.LowerBoundGadgets

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 3.2 (Part 2): Proposition 2 (General Lower Bound on LZ77 Sensitivity)

This module completes Section 3.2 (`main.tex:889-970`) and Proposition `\label{prop:lower-general}`
(`main.tex:179-185`) of Bathie, Huber, Lagarde, and Zemmari (`arXiv:2602.19649`).

## Main results

- `not_prop_lower_general_k_eq_one`: public refutation of the literal $k = 1$ boundary case of
  Proposition `\label{prop:lower-general}` across all alphabets and words.
- `prop_lower_general`: sharp Proposition `\label{prop:lower-general}` for all $k \ge 2$ and
  $\varepsilon > 0$.
- `prop_lower_additive_k`: decoupled additive-$k$ lower bound showing $C_{\mathrm{LZ77}}(w') \ge k$
  while $C_{\mathrm{LZ77}}(w) \le \varepsilon k$ at exact Hamming distance $k$.
-/

public section

namespace Papers.arxiv_2602_19649

/-- **Refutation of literal Proposition 2 at $k = 1$** (`\label{prop:lower-general}`,
`main.tex:179-185`): for $k = 1$ and $\varepsilon = 1/10 > 0$, over *every* alphabet $\alpha$ and
*every* pair of words $w, w' : \mathrm{List}\ \alpha$ with $w' \in B(w, 1)$, we have
$C_{\mathrm{LZ77}}(w') \le 2 C_{\mathrm{LZ77}}(w) < (3 C_{\mathrm{LZ77}}(w) + 1)(1 - 1/10)$. -/
theorem not_prop_lower_general_k_eq_one (α : Type*) [DecidableEq α] :
    ¬ ∃ (w w' : List α), w' ∈ hammingBall w 1 ∧
      ((3 * (lz77Complexity w : ℝ) + 1) * (1 - 1 / 10) ≤ (lz77Complexity w' : ℝ)) := by
  rintro ⟨w, w', hw', hge⟩
  have h2 : (lz77Complexity w' : ℝ) ≤ 2 * (lz77Complexity w : ℝ) := by
    exact_mod_cast lz77Complexity_le_two_mul_of_hammingDist_le_one hw'
  have hnn : (0 : ℝ) ≤ (lz77Complexity w : ℝ) := Nat.cast_nonneg _
  linarith

private def encodeVSymPadNat (p d : ℕ) : VSym p ⊕ (Fin d × Bool) → ℕ
  | .inl .c => 0
  | .inl .d => 1
  | .inl .f => 2
  | .inl (.e j) => 3 + j.1
  | .inr (i, false) => p + 5 + 2 * i.1
  | .inr (i, true) => p + 5 + 2 * i.1 + 1

private theorem encodeVSymPadNat_lt (p d : ℕ) (x : VSym p ⊕ (Fin d × Bool)) :
    encodeVSymPadNat p d x < p + 5 + 2 * d := by
  rcases x with (_ | _ | _ | j) | ⟨i, _ | _⟩ <;> simp only [encodeVSymPadNat] <;> omega

private def encodeVSymPad (p d : ℕ) (x : VSym p ⊕ (Fin d × Bool)) : Fin (p + 5 + 2 * d) :=
  ⟨encodeVSymPadNat p d x, encodeVSymPadNat_lt p d x⟩

private theorem encodeVSymPad_injective (p d : ℕ) : Function.Injective (encodeVSymPad p d) := by
  rintro ((_ | _ | _ | j₁) | ⟨i₁, _ | _⟩) ((_ | _ | _ | j₂) | ⟨i₂, _ | _⟩) h <;>
    (have hnat := Fin.mk.inj h; simp [encodeVSymPadNat] at hnat) <;>
    first
    | rfl
    | omega
    | exact congrArg (Sum.inl ∘ VSym.e) (Fin.ext (by omega))
    | exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega)) rfl)

/-- **Proposition 2** (`\label{prop:lower-general}`, `main.tex:179-185, 892-970`, sharp form for
all $k \ge 2$): for every integer $k \ge 2$ and every $\varepsilon > 0$, there exist a finite
alphabet `Fin N` and nonempty words $w, w' : \mathrm{List}\ (\mathrm{Fin}\ N)$ with
$w' \in B(w, k)$ and exact Hamming distance $\Delta(w, w') = k$ such that
$$C_{\mathrm{LZ77}}(w') \ge (3 \cdot C_{\mathrm{LZ77}}(w) + k)(1 - \varepsilon).$$ -/
theorem prop_lower_general {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (w w' : List (Fin N)),
      w ≠ [] ∧ w' ∈ hammingBall w k ∧ wordHammingDist w w' = k ∧
      (3 * (lz77Complexity w : ℝ) + k) * (1 - ε) ≤ (lz77Complexity w' : ℝ) := by
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ, d = k - 2 := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ,
      m = if ε ≤ 1 then max (4 * k) (Nat.ceil (6 / ε) + 2) else 1 := ⟨_, rfl⟩
  obtain ⟨p, hp_def⟩ : ∃ p : ℕ, p = triNum m := ⟨_, rfl⟩
  let padW : List (VSym p ⊕ (Fin d × Bool)) :=
    (List.finRange d).map fun i ↦ Sum.inr (i, false)
  let padW' : List (VSym p ⊕ (Fin d × Bool)) :=
    (List.finRange d).map fun i ↦ Sum.inr (i, true)
  let W : List (VSym p ⊕ (Fin d × Bool)) := (vWord p).map Sum.inl ++ padW
  let W' : List (VSym p ⊕ (Fin d × Bool)) := (vEdited p).map Sum.inl ++ padW'
  let f := encodeVSymPad p d
  have hf : Function.Injective f := encodeVSymPad_injective p d
  have hv := wordHammingDist_vWord_vEdited p
  have hlen_W : W'.length = W.length := by simp [W, W', padW, padW', hv.2]
  have hdist_pad : wordHammingDist padW padW' = d := by
    have hmism : mismatchPositions padW padW' = Finset.range d := by
      ext idx
      simp only [Finset.mem_range]
      rw [mem_mismatchPositions_iff (w := padW) (w' := padW') (by simp [padW, padW'])]
      constructor
      · rintro ⟨hlt, _⟩
        simpa [padW] using hlt
      · intro hlt
        refine ⟨by simpa [padW] using hlt, ?_⟩
        simp [padW, padW']
    simp [wordHammingDist_eq_card_mismatchPositions, hmism]
  have hdist_W : wordHammingDist W W' = k := by
    rw [wordHammingDist_append (by simp [hv.2]) (by simp [padW, padW']),
      wordHammingDist_map_of_injective Sum.inl_injective, hv.1, hdist_pad]
    omega
  refine ⟨p + 5 + 2 * d, W.map f, W'.map f, ?_, ?_, ?_, ?_⟩
  · simp [W, vWord_ne_nil]
  · exact ⟨by simp [hlen_W], by rw [wordHammingDist_map_of_injective hf, hdist_W]⟩
  · rw [wordHammingDist_map_of_injective hf, hdist_W]
  · rw [lz77Complexity_map_of_injective hf, lz77Complexity_map_of_injective hf]
    obtain ⟨vw_init, vw_sym, hvw_eq, hvw_not⟩ := vWord_end_fresh p
    obtain ⟨ve_init, ve_sym, hve_eq, hve_not⟩ := vEdited_end_fresh p
    have hCW : lz77Complexity W = lz77Complexity (vWord p) + d := by
      dsimp only [W]
      rw [lz77Complexity_append_of_disjoint, lz77Complexity_map_of_injective Sum.inl_injective]
      · have hnd : padW.Nodup := (List.nodup_finRange d).map fun i j h ↦ by
          simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at h
          exact h
        rw [lz77Complexity_nodup_eq_length hnd]
        simp [padW]
      · intro u_init sym hu_eq
        have hv_end : (vWord p).map (Sum.inl (β := Fin d × Bool)) =
            vw_init.map Sum.inl ++ [Sum.inl vw_sym] := by
          simp [hvw_eq]
        rw [hv_end] at hu_eq
        obtain ⟨hu_pre, hsym_val⟩ := append_singleton_inj hu_eq.symm
        rw [hu_pre, hsym_val]
        simp only [List.mem_map, Sum.inl.injEq, not_exists, not_and]
        rintro x hx rfl
        exact hvw_not hx
      · intro a ha
        simp only [padW, List.mem_map, List.mem_finRange, true_and] at ha
        obtain ⟨_, rfl⟩ := ha
        simp
    have hCW' : lz77Complexity W' = lz77Complexity (vEdited p) + d := by
      dsimp only [W']
      rw [lz77Complexity_append_of_disjoint, lz77Complexity_map_of_injective Sum.inl_injective]
      · have hnd : padW'.Nodup := (List.nodup_finRange d).map fun i j h ↦ by
          simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at h
          exact h
        rw [lz77Complexity_nodup_eq_length hnd]
        simp [padW']
      · intro u_init sym hu_eq
        have hv_end : (vEdited p).map (Sum.inl (β := Fin d × Bool)) =
            ve_init.map Sum.inl ++ [Sum.inl ve_sym] := by
          simp [hve_eq]
        rw [hv_end] at hu_eq
        obtain ⟨hu_pre, hsym_val⟩ := append_singleton_inj hu_eq.symm
        rw [hu_pre, hsym_val]
        simp only [List.mem_map, Sum.inl.injEq, not_exists, not_and]
        rintro x hx rfl
        exact hve_not hx
      · intro a ha
        simp only [padW', List.mem_map, List.mem_finRange, true_and] at ha
        obtain ⟨_, rfl⟩ := ha
        simp
    rw [hCW, hCW', lz77Complexity_vWord, lz77Complexity_vEdited]
    obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = lz77Complexity (vBlock p p ⟨p + 1, by omega⟩) := ⟨_, rfl⟩
    rw [← hs_def]
    by_cases hε1 : ε ≤ 1
    · have hm_eq : m = max (4 * k) (Nat.ceil (6 / ε) + 2) := by simp [hm_def, hε1]
      have hs_le : s ≤ 2 * m + 4 := by
        subst hp_def
        exact hs_def ▸ lz77Complexity_vBlock_triNum_le m
      have hm_ge_4k : 4 * k ≤ m := hm_eq ▸ le_max_left _ _
      have hm_ge_ceil : Nat.ceil (6 / ε) + 2 ≤ m := hm_eq ▸ le_max_right _ _
      have hceil : (6 / ε : ℝ) ≤ (Nat.ceil (6 / ε) : ℝ) := Nat.le_ceil _
      have hm_real : (6 / ε : ℝ) ≤ (m : ℝ) :=
        hceil.trans (by exact_mod_cast (Nat.le_add_right _ 2).trans hm_ge_ceil)
      have hεm : 6 ≤ ε * (m : ℝ) := by
        have := (div_le_iff₀ hε).mp hm_real
        linarith
      have hp_quad : (m : ℝ) * ((m : ℝ) + 1) ≤ 2 * ((p : ℝ) + 1) := by
        have htri : 2 * p = m * (m + 1) := hp_def ▸ two_mul_triNum m
        have : m * (m + 1) ≤ 2 * (p + 1) := by omega
        exact_mod_cast this
      have h3C_nat : 3 * (s + (p + 1) + d) + k ≤ 3 * (p + 1) + 9 * (m + 1) := by omega
      have h3C_real : 3 * ((s + (p + 1) + d : ℕ) : ℝ) + (k : ℝ) ≤
          3 * ((p : ℝ) + 1) + 9 * ((m : ℝ) + 1) := by
        exact_mod_cast h3C_nat
      have hC'_real : 3 * ((p : ℝ) + 1) ≤ ((s + 3 * (p + 1) + d : ℕ) : ℝ) := by
        have : 3 * (p + 1) ≤ s + 3 * (p + 1) + d := by omega
        exact_mod_cast this
      have h1mε : 0 ≤ 1 - ε := by linarith
      have hm_pos : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hkey : 9 * ((m : ℝ) + 1) ≤ 3 * ε * ((p : ℝ) + 1) := by
        nlinarith
      push_cast at h3C_real hC'_real ⊢
      nlinarith
    · push Not at hε1
      have hneg : 1 - ε ≤ 0 := by linarith
      have hpos_lhs : (0 : ℝ) ≤ 3 * ((s + (p + 1) + d : ℕ) : ℝ) + (k : ℝ) := by positivity
      have hpos_rhs : (0 : ℝ) ≤ ((s + 3 * (p + 1) + d : ℕ) : ℝ) := by positivity
      push_cast at hpos_lhs hpos_rhs ⊢
      nlinarith

private def encodeUSymNat (k' : ℕ) : USym k' → ℕ
  | .b => 0
  | .a i => 1 + i.1
  | .sharp l => k' + 2 + l.1

private theorem encodeUSymNat_lt (k' : ℕ) (x : USym k') : encodeUSymNat k' x < 2 * k' + 2 := by
  rcases x with _ | i | l <;> simp only [encodeUSymNat] <;> omega

private def encodeUSym (k' : ℕ) (x : USym k') : Fin (2 * k' + 2) :=
  ⟨encodeUSymNat k' x, encodeUSymNat_lt k' x⟩

private theorem encodeUSym_injective (k' : ℕ) : Function.Injective (encodeUSym k') := by
  intro x y h
  have hnat : encodeUSymNat k' x = encodeUSymNat k' y := Fin.mk.inj h
  rcases x with _ | i₁ | l₁ <;>
    rcases y with _ | i₂ | l₂ <;>
    simp only [encodeUSymNat] at hnat
  · rfl
  · omega
  · omega
  · omega
  · exact congrArg USym.a (Fin.ext (by omega))
  · omega
  · omega
  · omega
  · exact congrArg USym.sharp (Fin.ext (by omega))

/-- **Decoupled additive-$k$ lower bound** (`main.tex:893, 919-922`): for every $\varepsilon > 0$
and $k_0 \in \mathbb{N}$, the $(u, u')$ gadget produces an edit budget $k \ge k_0$, a finite
alphabet `Fin N`, and words $w, w' : \mathrm{List}\ (\mathrm{Fin}\ N)$ with $w' \in B(w, k)$ and
$\Delta(w, w') = k$ such that $C_{\mathrm{LZ77}}(w) \le \varepsilon k$ while
$C_{\mathrm{LZ77}}(w') \ge k$. -/
theorem prop_lower_additive_k {ε : ℝ} (hε : 0 < ε) (k₀ : ℕ) :
    ∃ (k N : ℕ) (w w' : List (Fin N)),
      k₀ ≤ k ∧ w ≠ [] ∧ w' ∈ hammingBall w k ∧ wordHammingDist w w' = k ∧
      (lz77Complexity w : ℝ) ≤ ε * (k : ℝ) ∧
      (k : ℝ) ≤ (lz77Complexity w' : ℝ) := by
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = Nat.ceil (2 / ε) + 1 := ⟨_, rfl⟩
  obtain ⟨k', hk'_def⟩ : ∃ k' : ℕ, k' = max k₀ (m + 1) := ⟨_, rfl⟩
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = (m + 1) * k' := ⟨_, rfl⟩
  let f := encodeUSym k'
  have hf : Function.Injective f := encodeUSym_injective k'
  have hu_dist := wordHammingDist_uWord_uEdited m k'
  refine ⟨k, 2 * k' + 2, (uWord m k').map f, (uEdited m k').map f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hk' : k₀ ≤ k' := hk'_def ▸ le_max_left _ _
    rw [hk_def]
    nlinarith
  · simp [uWord_ne_nil]
  · refine ⟨by simp [hu_dist.2], ?_⟩
    rw [wordHammingDist_map_of_injective hf, hu_dist.1, ← hk_def]
  · rw [wordHammingDist_map_of_injective hf, hu_dist.1, ← hk_def]
  · rw [lz77Complexity_map_of_injective hf, lz77Complexity_uWord]
    have hceil : (2 / ε : ℝ) ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
    have hm1_gt : (2 / ε : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
      hceil.trans (by rw [hm_def]; exact_mod_cast Nat.le_add_right _ 2)
    have hεm : 2 ≤ ε * ((m + 1 : ℕ) : ℝ) := by
      have := (div_le_iff₀ hε).mp hm1_gt
      linarith
    have hk'_ge : m + 1 ≤ k' := hk'_def ▸ le_max_right _ _
    have hsum_le : m + 1 + k' ≤ 2 * k' := by omega
    have hsum_real : ((m + 1 + k' : ℕ) : ℝ) ≤ 2 * (k' : ℝ) := by exact_mod_cast hsum_le
    have hk_real : (k : ℝ) = ((m + 1 : ℕ) : ℝ) * (k' : ℝ) := by rw [hk_def]; push_cast; ring
    have hk'_nn : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg _
    rw [hk_real]
    nlinarith
  · rw [lz77Complexity_map_of_injective hf, lz77Complexity_uEdited]
    have : k ≤ (m + 1) * (k' + 1) + k' := by rw [hk_def]; nlinarith
    exact_mod_cast this

end Papers.arxiv_2602_19649
