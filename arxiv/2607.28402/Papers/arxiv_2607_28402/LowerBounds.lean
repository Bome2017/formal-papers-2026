module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28402.LowerBoundCore
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# General Family Lower Bounds & Total Oracle Lower Bound (`arXiv:2607.28402`, §3.1–3.2)

This module proves:

* `lem_lower_bound_size`, `lem_lower_bound_partial_size`, `lem_lower_bound_size_prob`
  (`lem:lower_bound_size`, `main.tex:194-199`)
* `lem_lower_bound_depth_1`, `lem_lower_bound_depth_1_prob`
  (`lem:lower_bound_depth_1`, `main.tex:208-213`)
* `lem_lower_bound_depth_2`, `lem_lower_bound_partial_depth_2`, `lem_lower_bound_depth_2_prob`
  (`lem:lower_bound_depth_2`, `main.tex:218-225`)
* `thm_lower_bound_general` (`thm:lower_bound_general`, `main.tex:232-234`)
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset Matrix

/-! ### Section 3.1: General family lower bounds (`lem:lower_bound_size`, `depth_1`, `depth_2`) -/

private theorem ket_injective {N : ℕ} :
    Function.Injective (fun x : Fin N → Bool => (ket x : Qubits N)) := by
  intro x y h
  by_contra hne
  have h1 := congrArg (fun ψ : Qubits N => ψ.ofLp x) h
  simp [ket_apply, hne] at h1

private theorem card_filter_ge_add (D m : ℕ) :
    (Finset.univ.filter (fun q : Fin (D + m) => D ≤ q.val)).card = m := by
  have h1 : (Finset.univ : Finset (Fin m)).card =
      (Finset.univ.filter (fun q : Fin (D + m) => D ≤ q.val)).card := by
    refine Finset.card_bij (fun (i : Fin m) (_ : i ∈ Finset.univ) =>
        (⟨D + i.val, by omega⟩ : Fin (D + m))) ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro a _ b' _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro q hq
      have hqD : D ≤ q.val := (Finset.mem_filter.mp hq).2
      exact ⟨⟨q.val - D, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  simpa using h1.symm

private theorem card_filter_band (n b m : ℕ) :
    (Finset.univ.filter (fun q : Fin (n + b + m) => n ≤ q.val ∧ q.val < n + b)).card = b := by
  have h1 : (Finset.univ : Finset (Fin b)).card =
      (Finset.univ.filter (fun q : Fin (n + b + m) => n ≤ q.val ∧ q.val < n + b)).card := by
    refine Finset.card_bij (fun (j : Fin b) (_ : j ∈ Finset.univ) =>
        (⟨n + j.val, by omega⟩ : Fin (n + b + m))) ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro a _ c _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro q hq
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hq).2
      exact ⟨⟨q.val - n, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  simpa using h1.symm

/-- **Lemma (`lem:lower_bound_size`, Part 1, `main.tex:194-196`)**:
For any nonempty finite gate set `G` of max arity `k ≥ 2`, `1 ≤ n + b`, and `s : ℕ`, with
`W_s = n + b + min m (k * s)`, the number of functions `f ∈ F` with `S_G(f, m) ≤ s` is at most
`(s + 1) * (|G| * W_s ^ k) ^ s`. -/
theorem lem_lower_bound_size {n b m k : ℕ} (hnb : 1 ≤ n + b)
    (G : Finset (Σ r, Gate r)) (hGne : G.Nonempty) (hG : ∀ g ∈ G, 1 ≤ g.1 ∧ g.1 ≤ k)
    (F : Finset ((Fin n → Bool) → (Fin b → Bool))) (s : ℕ) :
    (F.filter (fun f => optSize G f m ≤ (s : ENat))).card ≤
      (s + 1) * (G.card * (n + b + min m (k * s)) ^ k) ^ s := by
  classical
  let m' := min m (k * s)
  let W_s := n + b + m'
  let S_f := F.filter (fun f => optSize G f m ≤ (s : ENat))
  have hex : ∀ f ∈ S_f, ∃ C' ∈ circuitsUpTo W_s G s, ImplementsBooleanOracle f C' := by
    intro f hf
    have hsz : HasSizeAtMost G f m s := (optSize_le_iff G f m s).mp (Finset.mem_filter.mp hf).2
    obtain ⟨C, hOver, hImpl, hLen⟩ := (hasSizeAtMost_iff G f m s).mp hsz
    have hAcard : ((circuitWires C).filter (fun q => n + b ≤ q.val)).card ≤ m' := by
      have h1 : ((circuitWires C).filter (fun q => n + b ≤ q.val)).card ≤ m := by
        have hsub : (circuitWires C).filter (fun q => n + b ≤ q.val) ⊆
            Finset.univ.filter (fun q : Fin (n + b + m) => n + b ≤ q.val) :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        exact (Finset.card_le_card hsub).trans (card_filter_ge_add (n + b) m).le
      have h2 : ((circuitWires C).filter (fun q => n + b ≤ q.val)).card ≤ k * s := by
        calc ((circuitWires C).filter _).card ≤ (circuitWires C).card := Finset.card_filter_le _ _
          _ ≤ k * C.length := card_circuitWires_le C (fun g hg => (hG _ (hOver g hg)).2)
          _ ≤ k * s := Nat.mul_le_mul_left k hLen
      exact le_min h1 h2
    obtain ⟨e, he_fix, he_cov⟩ :=
      exists_data_fixing_emb (D := n + b) (m := m) (m' := m') (Nat.min_le_left _ _)
        (circuitWires C) hAcard
    obtain ⟨C', hmap, hlen', hOver'⟩ := exists_pullback_circuit e C he_cov
    refine ⟨C', mem_circuitsUpTo.mpr ⟨hOver' _ hOver, by omega⟩, ?_⟩
    rw [implementsBooleanOracle_iff]
    intro x t
    have hact := (implementsBooleanOracle_iff f C).mp hImpl x t
    rw [← hmap] at hact
    exact eval_ket_pullback_padZero e he_fix C' _ _ hact
  -- Inject `S_f` into `circuitsUpTo W_s G s`: two distinct functions cannot share a circuit!
  let pick : ((Fin n → Bool) → (Fin b → Bool)) → Circuit W_s := fun f =>
    if h : f ∈ S_f then (hex f h).choose else []
  have hpick_mem : ∀ f ∈ S_f, pick f ∈ circuitsUpTo W_s G s := fun f hf => by
    simp only [pick, hf, ↓reduceDIte]; exact (hex f hf).choose_spec.1
  have hpick_inj : Set.InjOn pick S_f := fun f₁ hf₁ f₂ hf₂ heq => by
    have hf₁' : f₁ ∈ S_f := Finset.mem_coe.mp hf₁
    have hf₂' : f₂ ∈ S_f := Finset.mem_coe.mp hf₂
    have h1 : ImplementsBooleanOracle f₁ (pick f₁) := by
      simp only [pick, hf₁', ↓reduceDIte]; exact (hex f₁ hf₁').choose_spec.2
    have h2 : ImplementsBooleanOracle f₂ (pick f₁) := by
      rw [heq]; simp only [pick, hf₂', ↓reduceDIte]; exact (hex f₂ hf₂').choose_spec.2
    funext x
    have hk1 := (implementsBooleanOracle_iff f₁ _).mp h1 x (fun _ => false)
    have hk2 := (implementsBooleanOracle_iff f₂ _).mp h2 x (fun _ => false)
    have hpad := padZero_injective (n + b) m' (ket_injective (hk1.symm.trans hk2))
    funext j
    have hv := congrFun hpad (Fin.natAdd n j)
    simp only [Fin.append_right, Bool.false_xor] at hv
    exact hv
  calc S_f.card = (S_f.image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
    _ ≤ (circuitsUpTo W_s G s).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hpick_mem)
    _ ≤ (s + 1) * (G.card * W_s ^ k) ^ s :=
        card_circuitsUpTo_le W_s k G hGne (by omega) hG s

/-- Partial-function version of `lem:lower_bound_size` on a fixed effective support `X`. -/
theorem lem_lower_bound_partial_size {n b m k : ℕ} (hnb : 1 ≤ n + b)
    (G : Finset (Σ r, Gate r)) (hGne : G.Nonempty) (hG : ∀ g ∈ G, 1 ≤ g.1 ∧ g.1 ≤ k)
    (X : Finset (Fin n → Bool))
    (F : Finset ((Fin n → Bool) → (Fin b → Option Bool)))
    (hF : ∀ f ∈ F, IsPartialBooleanFun X f) (s : ℕ) :
    (F.filter (fun f => optPartialSize G X f m ≤ (s : ENat))).card ≤
      (s + 1) * (G.card * (n + b + min m (k * s)) ^ k) ^ s := by
  classical
  let m' := min m (k * s)
  let W_s := n + b + m'
  let S_f := F.filter (fun f => optPartialSize G X f m ≤ (s : ENat))
  have hex : ∀ f ∈ S_f, ∃ C' ∈ circuitsUpTo W_s G s, ImplementsPartialBooleanOracle X f C' := by
    intro f hf
    have hsz : HasPartialSizeAtMost G X f m s :=
      (optPartialSize_le_iff G X f m s).mp (Finset.mem_filter.mp hf).2
    obtain ⟨C, hOver, hImpl, hLen⟩ := (hasPartialSizeAtMost_iff G X f m s).mp hsz
    have hAcard : ((circuitWires C).filter (fun q => n + b ≤ q.val)).card ≤ m' := by
      have h1 : ((circuitWires C).filter (fun q => n + b ≤ q.val)).card ≤ m := by
        have hsub : (circuitWires C).filter (fun q => n + b ≤ q.val) ⊆
            Finset.univ.filter (fun q : Fin (n + b + m) => n + b ≤ q.val) :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        exact (Finset.card_le_card hsub).trans (card_filter_ge_add (n + b) m).le
      have h2 : ((circuitWires C).filter (fun q => n + b ≤ q.val)).card ≤ k * s := by
        calc ((circuitWires C).filter _).card ≤ (circuitWires C).card := Finset.card_filter_le _ _
          _ ≤ k * C.length := card_circuitWires_le C (fun g hg => (hG _ (hOver g hg)).2)
          _ ≤ k * s := Nat.mul_le_mul_left k hLen
      exact le_min h1 h2
    obtain ⟨e, he_fix, he_cov⟩ :=
      exists_data_fixing_emb (D := n + b) (m := m) (m' := m') (Nat.min_le_left _ _)
        (circuitWires C) hAcard
    obtain ⟨C', hmap, hlen', hOver'⟩ := exists_pullback_circuit e C he_cov
    refine ⟨C', mem_circuitsUpTo.mpr ⟨hOver' _ hOver, by omega⟩, ?_⟩
    rw [implementsPartialBooleanOracle_iff]
    intro x hx t
    have hact := (implementsPartialBooleanOracle_iff X f C).mp hImpl x hx t
    rw [← hmap] at hact
    exact eval_ket_pullback_padZero e he_fix C' _ _ hact
  let pick : ((Fin n → Bool) → (Fin b → Option Bool)) → Circuit W_s := fun f =>
    if h : f ∈ S_f then (hex f h).choose else []
  have hpick_mem : ∀ f ∈ S_f, pick f ∈ circuitsUpTo W_s G s := fun f hf => by
    simp only [pick, hf, ↓reduceDIte]; exact (hex f hf).choose_spec.1
  have hpick_inj : Set.InjOn pick S_f := fun f₁ hf₁ f₂ hf₂ heq => by
    have hf₁' : f₁ ∈ S_f := Finset.mem_coe.mp hf₁
    have hf₂' : f₂ ∈ S_f := Finset.mem_coe.mp hf₂
    have h1 : ImplementsPartialBooleanOracle X f₁ (pick f₁) := by
      simp only [pick, hf₁', ↓reduceDIte]; exact (hex f₁ hf₁').choose_spec.2
    have h2 : ImplementsPartialBooleanOracle X f₂ (pick f₁) := by
      rw [heq]; simp only [pick, hf₂', ↓reduceDIte]; exact (hex f₂ hf₂').choose_spec.2
    have hp1 := (isPartialBooleanFun_iff X f₁).mp (hF f₁ (Finset.mem_filter.mp hf₁').1)
    have hp2 := (isPartialBooleanFun_iff X f₂).mp (hF f₂ (Finset.mem_filter.mp hf₂').1)
    funext x j
    by_cases hx : x ∈ X
    · have hk1 := (implementsPartialBooleanOracle_iff X f₁ _).mp h1 x hx (fun _ => false)
      have hk2 := (implementsPartialBooleanOracle_iff X f₂ _).mp h2 x hx (fun _ => false)
      have hpad := padZero_injective (n + b) m' (ket_injective (hk1.symm.trans hk2))
      have hv := congrFun hpad (Fin.natAdd n j)
      simp only [Fin.append_right, Bool.false_xor] at hv
      have hs1 := hp1.1 x hx j
      have hs2 := hp2.1 x hx j
      cases h1j : f₁ x j <;> cases h2j : f₂ x j <;> simp_all
    · rw [hp1.2 x hx j, hp2.2 x hx j]
  calc S_f.card = (S_f.image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
    _ ≤ (circuitsUpTo W_s G s).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hpick_mem)
    _ ≤ (s + 1) * (G.card * W_s ^ k) ^ s :=
        card_circuitsUpTo_le W_s k G hGne (by omega) hG s

/-- Elementary helper: `s + 1 ≤ 2 ^ s` for all `s : ℕ`. -/
theorem succ_le_two_pow (s : ℕ) : s + 1 ≤ 2 ^ s := by
  induction s with
  | zero => decide
  | succ s ih => rw [pow_succ]; omega

/-- Elementary helper converting a counting bound `(s + 1) * (|G| * W^k)^s` into a probability
bound `≤ 2^(-ε H)`. -/
theorem prob_bound_of_count_le {M : ℕ} (hM : 2 ≤ M) {c : ℕ} {Gcard k s : ℕ}
    {W_R ε : ℝ} (hG : 1 ≤ Gcard) (hW : 1 ≤ W_R) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hcount : (c : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * ((Gcard : ℝ) * W_R ^ k) ^ s)
    (hs : (s : ℝ) ≤ ((1 - ε) * Real.logb 2 M) /
      (1 + Real.logb 2 Gcard + k * Real.logb 2 W_R)) :
    (c : ℝ) / M ≤ (2 : ℝ) ^ (-ε * Real.logb 2 M) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hGpos : (0 : ℝ) < (Gcard : ℝ) := by exact_mod_cast hG
  have hWpos : (0 : ℝ) < W_R := by linarith
  have hlogG : 0 ≤ Real.logb 2 Gcard := Real.logb_nonneg (by norm_num) (by exact_mod_cast hG)
  have hlogW : 0 ≤ Real.logb 2 W_R := Real.logb_nonneg (by norm_num) hW
  have hden_pos : (0 : ℝ) < 1 + Real.logb 2 Gcard + k * Real.logb 2 W_R := by positivity
  have hs_mul : (s : ℝ) * (1 + Real.logb 2 Gcard + k * Real.logb 2 W_R) ≤
      (1 - ε) * Real.logb 2 M := (le_div_iff₀ hden_pos).mp hs
  have hbase_eq : (2 : ℝ) ^ (Real.logb 2 Gcard + k * Real.logb 2 W_R) =
      (Gcard : ℝ) * W_R ^ k := by
    rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hGpos,
      mul_comm (k : ℝ) (Real.logb 2 W_R), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hWpos, Real.rpow_natCast]
  have hs1 : ((s + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (s : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast succ_le_two_pow s
  have hpow : ((Gcard : ℝ) * W_R ^ k) ^ s =
      (2 : ℝ) ^ ((s : ℝ) * (Real.logb 2 Gcard + k * Real.logb 2 W_R)) := by
    rw [← hbase_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  have hc_le : (c : ℝ) ≤ (2 : ℝ) ^ ((1 - ε) * Real.logb 2 M) := by
    calc (c : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * ((Gcard : ℝ) * W_R ^ k) ^ s := hcount
      _ ≤ (2 : ℝ) ^ (s : ℝ) *
            (2 : ℝ) ^ ((s : ℝ) * (Real.logb 2 Gcard + k * Real.logb 2 W_R)) := by
          rw [hpow]
          exact mul_le_mul_of_nonneg_right hs1 (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ ((s : ℝ) * (1 + Real.logb 2 Gcard + k * Real.logb 2 W_R)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ ((1 - ε) * Real.logb 2 M) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_mul
  rw [div_le_iff₀ hMpos]
  calc (c : ℝ) ≤ (2 : ℝ) ^ ((1 - ε) * Real.logb 2 M) := hc_le
    _ = (2 : ℝ) ^ (-ε * Real.logb 2 M) * (2 : ℝ) ^ Real.logb 2 M := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ = (2 : ℝ) ^ (-ε * Real.logb 2 M) * (M : ℝ) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hMpos]

/-- **Lemma (`lem:lower_bound_size`, Part 2, `main.tex:197-198`)**:
Probability form of the circuit-size lower bound for any family `F` with `|F| ≥ 2`. -/
theorem lem_lower_bound_size_prob {n b m k : ℕ} (hnb : 1 ≤ n + b)
    (G : Finset (Σ r, Gate r)) (hGne : G.Nonempty) (hG : ∀ g ∈ G, 1 ≤ g.1 ∧ g.1 ≤ k)
    (F : Finset ((Fin n → Bool) → (Fin b → Bool))) (hF : 2 ≤ F.card)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let H := Real.logb 2 F.card
    let W_H := (n + b : ℝ) + min (m : ℝ) ((k : ℝ) * H)
    let s_ε := ((1 - ε) * H) / (1 + Real.logb 2 G.card + (k : ℝ) * Real.logb 2 W_H)
    ((@Finset.filter _ (fun f => ∃ t : ℕ, optSize G f m = t ∧ (t : ℝ) ≤ s_ε)
        (Classical.decPred _) F).card : ℝ) / F.card ≤
      (2 : ℝ) ^ (-ε * H) := by
  classical
  intro H W_H s_ε
  have hH_pos : (0 : ℝ) < H :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < F.card))
  have hW_ge : (1 : ℝ) ≤ W_H := by
    have hnbR : (1 : ℝ) ≤ (n + b : ℝ) := by exact_mod_cast hnb
    have hmin : (0 : ℝ) ≤ min (m : ℝ) ((k : ℝ) * H) := le_min (Nat.cast_nonneg m) (by positivity)
    linarith
  have hlogG : 0 ≤ Real.logb 2 G.card :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hGne.card_pos)
  have hlogW : 0 ≤ Real.logb 2 W_H := Real.logb_nonneg (by norm_num) hW_ge
  have hden_ge : (1 : ℝ) ≤ 1 + Real.logb 2 G.card + (k : ℝ) * Real.logb 2 W_H := by
    have : 0 ≤ (k : ℝ) * Real.logb 2 W_H := by positivity
    linarith
  have hs_nonneg : 0 ≤ s_ε := div_nonneg (mul_nonneg (by linarith) hH_pos.le) (by linarith)
  have hs_le_H : s_ε ≤ H := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  let s : ℕ := Nat.floor s_ε
  have hs_le : (s : ℝ) ≤ s_ε := Nat.floor_le hs_nonneg
  have hsub : F.filter (fun f => ∃ t : ℕ, optSize G f m = t ∧ (t : ℝ) ≤ s_ε) ⊆
      F.filter (fun f => optSize G f m ≤ (s : ENat)) := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfF, t, ht, htle⟩
    refine Finset.mem_filter.mpr ⟨hfF, ?_⟩
    rw [ht, Nat.cast_le]
    exact Nat.le_floor htle
  have hWs_le : ((n + b + min m (k * s) : ℕ) : ℝ) ≤ W_H := by
    push_cast
    have hmin : min (m : ℝ) ((k : ℝ) * (s : ℝ)) ≤ min (m : ℝ) ((k : ℝ) * H) :=
      min_le_min_left _ (mul_le_mul_of_nonneg_left (hs_le.trans hs_le_H) (Nat.cast_nonneg k))
    linarith
  have hcount : ((F.filter (fun f => ∃ t : ℕ, optSize G f m = t ∧ (t : ℝ) ≤ s_ε)).card : ℝ) ≤
      ((s + 1 : ℕ) : ℝ) * ((G.card : ℝ) * W_H ^ k) ^ s := by
    have h1 : (F.filter (fun f => ∃ t : ℕ, optSize G f m = t ∧ (t : ℝ) ≤ s_ε)).card ≤
        (s + 1) * (G.card * (n + b + min m (k * s)) ^ k) ^ s :=
      (Finset.card_le_card hsub).trans (lem_lower_bound_size hnb G hGne hG F s)
    have h1R : ((F.filter (fun f => ∃ t : ℕ, optSize G f m = t ∧ (t : ℝ) ≤ s_ε)).card : ℝ) ≤
        ((s + 1 : ℕ) : ℝ) * ((G.card : ℝ) * ((n + b + min m (k * s) : ℕ) : ℝ) ^ k) ^ s := by
      exact_mod_cast h1
    refine h1R.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hWs_le k)
        (Nat.cast_nonneg _)) s
  exact prob_bound_of_count_le hF hGne.card_pos hW_ge hε0 hε1 hcount hs_le

/-- **Lemma (`lem:lower_bound_depth_1`, Part 1, `main.tex:208-210`)**:
With `W = n + b + m`, the number of functions `f ∈ F` with `D_G(f, m) ≤ d` is at most
`(W * d + 1) * (|G| * W ^ k) ^ (W * d)`. -/
theorem lem_lower_bound_depth_1 {n b m k : ℕ} (hnb : 1 ≤ n + b)
    (G : Finset (Σ r, Gate r)) (hGne : G.Nonempty) (hG : ∀ g ∈ G, 1 ≤ g.1 ∧ g.1 ≤ k)
    (F : Finset ((Fin n → Bool) → (Fin b → Bool))) (d : ℕ) :
    let W := n + b + m
    (F.filter (fun f => optDepth G f m ≤ (d : ENat))).card ≤
      (W * d + 1) * (G.card * W ^ k) ^ (W * d) := by
  classical
  intro W
  have hsub : F.filter (fun f => optDepth G f m ≤ (d : ENat)) ⊆
      F.filter (fun f => optSize G f m ≤ ((W * d : ℕ) : ENat)) := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfF, hdep⟩
    refine Finset.mem_filter.mpr ⟨hfF, (optSize_le_iff G f m (W * d)).mpr ?_⟩
    obtain ⟨C, hOver, hImpl, hdC⟩ :=
      (hasDepthAtMost_iff G f m d).mp ((optDepth_le_iff G f m d).mp hdep)
    refine (hasSizeAtMost_iff G f m (W * d)).mpr ⟨C, hOver, hImpl, ?_⟩
    have hpos : ∀ g ∈ C, 0 < g.arity := fun g hg => (hG _ (hOver g hg)).1
    exact (length_le_mul_circuitDepth C hpos).trans (Nat.mul_le_mul_left W hdC)
  refine (Finset.card_le_card hsub).trans ((lem_lower_bound_size hnb G hGne hG F (W * d)).trans ?_)
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ?_) _)
  exact Nat.pow_le_pow_left (by omega) k

/-- **Lemma (`lem:lower_bound_depth_1`, Part 2, `main.tex:211-212`)**:
Probability form of the width-based depth lower bound. -/
theorem lem_lower_bound_depth_1_prob {n b m k : ℕ} (hnb : 1 ≤ n + b)
    (G : Finset (Σ r, Gate r)) (hGne : G.Nonempty) (hG : ∀ g ∈ G, 1 ≤ g.1 ∧ g.1 ≤ k)
    (F : Finset ((Fin n → Bool) → (Fin b → Bool))) (hF : 2 ≤ F.card)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let W := n + b + m
    let H := Real.logb 2 F.card
    let d_ε := ((1 - ε) * H) / ((W : ℝ) * (1 + Real.logb 2 G.card + (k : ℝ) * Real.logb 2 W))
    ((@Finset.filter _ (fun f => ∃ d : ℕ, optDepth G f m = d ∧ (d : ℝ) ≤ d_ε)
        (Classical.decPred _) F).card : ℝ) / F.card ≤
      (2 : ℝ) ^ (-ε * H) := by
  classical
  intro W H d_ε
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hW_ge : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
  have hH_pos : (0 : ℝ) < H :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < F.card))
  have hlogG : 0 ≤ Real.logb 2 G.card :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hGne.card_pos)
  have hlogW : 0 ≤ Real.logb 2 W := Real.logb_nonneg (by norm_num) hW_ge
  have hden_pos : (0 : ℝ) < 1 + Real.logb 2 G.card + (k : ℝ) * Real.logb 2 W := by positivity
  have hd_nonneg : 0 ≤ d_ε := div_nonneg (mul_nonneg (by linarith) hH_pos.le) (by positivity)
  let d : ℕ := Nat.floor d_ε
  have hd_le : (d : ℝ) ≤ d_ε := Nat.floor_le hd_nonneg
  have hsub : F.filter (fun f => ∃ t : ℕ, optDepth G f m = t ∧ (t : ℝ) ≤ d_ε) ⊆
      F.filter (fun f => optDepth G f m ≤ (d : ENat)) := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfF, t, ht, htle⟩
    exact Finset.mem_filter.mpr ⟨hfF, by rw [ht, Nat.cast_le]; exact Nat.le_floor htle⟩
  have hcount : ((F.filter (fun f => ∃ t : ℕ, optDepth G f m = t ∧ (t : ℝ) ≤ d_ε)).card : ℝ) ≤
      (((W * d : ℕ) + 1 : ℕ) : ℝ) * ((G.card : ℝ) * (W : ℝ) ^ k) ^ (W * d) := by
    have h1 := (Finset.card_le_card hsub).trans (lem_lower_bound_depth_1 hnb G hGne hG F d)
    exact_mod_cast h1
  have hWd_le : ((W * d : ℕ) : ℝ) ≤
      ((1 - ε) * H) / (1 + Real.logb 2 G.card + (k : ℝ) * Real.logb 2 W) := by
    push_cast
    calc (W : ℝ) * (d : ℝ) ≤ (W : ℝ) * d_ε := mul_le_mul_of_nonneg_left hd_le hW_pos.le
      _ = ((1 - ε) * H) / (1 + Real.logb 2 G.card + (k : ℝ) * Real.logb 2 W) := by
          dsimp only [d_ε]; field_simp [hW_pos.ne']
  exact prob_bound_of_count_le hF hGne.card_pos hW_ge hε0 hε1 hcount hWd_le

/-- **Lemma (`lem:lower_bound_depth_2`, Part 1, `main.tex:218-220`)**:
Causal light-cone counting bound: with `W_d = n + b + min m (b * k^d)` and
`S_d = b * ((k^d - 1) / (k - 1))`, the number of functions `f ∈ F` with `D_G(f, m) ≤ d` is at most
`(S_d + 1) * (|G| * W_d ^ k) ^ S_d`. -/
theorem lem_lower_bound_depth_2 {n b m k : ℕ} (hnb : 1 ≤ n + b) (hk : 2 ≤ k)
    (G : Finset (Σ r, Gate r)) (hGne : G.Nonempty) (hG : ∀ g ∈ G, 1 ≤ g.1 ∧ g.1 ≤ k)
    (F : Finset ((Fin n → Bool) → (Fin b → Bool))) (d : ℕ) :
    let W_d := n + b + min m (b * k ^ d)
    let S_d := b * ((k ^ d - 1) / (k - 1))
    (F.filter (fun f => optDepth G f m ≤ (d : ENat))).card ≤
      (S_d + 1) * (G.card * W_d ^ k) ^ S_d := by
  classical
  intro W_d S_d
  let m' := min m (b * k ^ d)
  let S_f := F.filter (fun f => optDepth G f m ≤ (d : ENat))
  let T : Finset (Fin (n + b + m)) := Finset.univ.filter (fun q => n ≤ q.val ∧ q.val < n + b)
  have hT_card : T.card = b := card_filter_band n b m
  -- For each `f ∈ S_f`, extract a compact light-cone circuit `C' : Circuit W_d` of length `≤ S_d`
  -- that determines `f(x)` via the `T`-bits of any nonzero amplitude of `C' |x, 0^b, 0^{m'}⟩`.
  let Determines (C' : Circuit W_d) (f : (Fin n → Bool) → (Fin b → Bool)) : Prop :=
    ∀ x : Fin n → Bool,
      (∃ z : Fin W_d → Bool,
        (Circuit.eval C' (ket (padZero (n + b) m' (Fin.append x (fun _ => false))))).ofLp z ≠ 0) ∧
      ∀ z : Fin W_d → Bool,
        (Circuit.eval C' (ket (padZero (n + b) m' (Fin.append x (fun _ => false))))).ofLp z ≠ 0 →
        ∀ j : Fin b, z ⟨n + j.val, by omega⟩ = f x j
  have hex : ∀ f ∈ S_f, ∃ C' ∈ circuitsUpTo W_d G S_d, Determines C' f := by
    intro f hf
    obtain ⟨C, hOver, hImpl, hdC⟩ :=
      (hasDepthAtMost_iff G f m d).mp ((optDepth_le_iff G f m d).mp (Finset.mem_filter.mp hf).2)
    obtain ⟨C_cone, C_rest, hcone_sub, hcone_len, hcone_wires, hrest_disj, hmat_split⟩ :=
      exists_lightCone_split hk C (fun g hg => hG _ (hOver g hg)) hdC T
    rw [hT_card] at hcone_len hcone_wires
    have hAcard : ((circuitWires C_cone).filter (fun q => n + b ≤ q.val)).card ≤ m' := by
      have h1 : ((circuitWires C_cone).filter (fun q => n + b ≤ q.val)).card ≤ m := by
        have hsub : (circuitWires C_cone).filter (fun q => n + b ≤ q.val) ⊆
            Finset.univ.filter (fun q : Fin (n + b + m) => n + b ≤ q.val) :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        exact (Finset.card_le_card hsub).trans (card_filter_ge_add (n + b) m).le
      exact le_min h1 ((Finset.card_filter_le _ _).trans hcone_wires)
    obtain ⟨e, he_fix, he_cov⟩ :=
      exists_data_fixing_emb (D := n + b) (m := m) (m' := m') (Nat.min_le_left _ _)
        (circuitWires C_cone) hAcard
    obtain ⟨C', hmap, hlen', hOver'⟩ := exists_pullback_circuit e C_cone he_cov
    have hcone_Over : Circuit.IsOver (G : Set (Σ r, Gate r)) C_cone :=
      fun g hg => hOver g (hcone_sub g hg)
    refine ⟨C', mem_circuitsUpTo.mpr ⟨hOver' _ hcone_Over, by omega⟩, fun x => ?_⟩
    have hact : Circuit.eval (C_cone ++ C_rest)
        (ket (padZero (n + b) m (Fin.append x (fun _ => false)))) =
        ket (padZero (n + b) m (Fin.append x (f x))) := by
      have h0 := (implementsBooleanOracle_iff f C).mp hImpl x (fun _ => false)
      have hfx : (fun j : Fin b => xor false (f x j)) = f x := by funext j; simp
      rw [hfx] at h0
      simpa [Circuit.eval, hmat_split] using h0
    obtain ⟨⟨Z0, hZ0⟩, hsup⟩ := lightCone_support_agrees C_cone C_rest T hrest_disj _ _ hact
    have hcomp_pad : padZero (n + b) m (Fin.append x (fun _ => false)) ∘ e =
        padZero (n + b) m' (Fin.append x (fun _ => false)) := by
      funext j
      simp only [Function.comp_apply, padZero_apply]
      by_cases hj : j.val < n + b
      · have hej : e j = ⟨j.val, by omega⟩ := by simpa using he_fix ⟨j.val, hj⟩
        simp [hej, hj]
      · have hge : ¬ (e j).val < n + b := fun hlt => by
          have heq : e ⟨(e j).val, by omega⟩ = e j := by simpa using he_fix ⟨(e j).val, hlt⟩
          have hv := congrArg Fin.val (e.injective heq); dsimp at hv; omega
        simp [hj, hge]
    constructor
    · refine ⟨Z0 ∘ e, ?_⟩
      rw [← hmap, Circuit.eval_ket_apply, Circuit.matrix_mapWires] at hZ0
      split_ifs at hZ0 with hAg
      · rwa [Circuit.eval_ket_apply, ← hcomp_pad]
      · exact absurd rfl hZ0
    · intro z hz j
      let Z : Fin (n + b + m) → Bool :=
        glue e z (padZero (n + b) m (Fin.append x (fun _ => false)))
      have hZ_nz : (Circuit.eval C_cone
          (ket (padZero (n + b) m (Fin.append x (fun _ => false))))).ofLp Z ≠ 0 := by
        rw [← hmap, Circuit.eval_ket_apply, Circuit.matrix_mapWires,
          ite_eq_left (agreeOff_glue e z _), glue_comp, hcomp_pad, ← Circuit.eval_ket_apply]
        exact hz
      have hqT : (⟨n + j.val, by omega⟩ : Fin (n + b + m)) ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      have hZq := hsup Z hZ_nz ⟨n + j.val, by omega⟩ hqT
      have hej : e ⟨n + j.val, by omega⟩ = ⟨n + j.val, by omega⟩ :=
        he_fix ⟨n + j.val, by omega⟩
      have hZval : Z ⟨n + j.val, by omega⟩ = z ⟨n + j.val, by omega⟩ := by
        dsimp only [Z]; rw [← hej, glue_apply_emb]
      rw [← hZval, hZq, padZero_apply, dite_eq_left (by dsimp; omega)]
      have hidx : (⟨n + j.val, by omega⟩ : Fin (n + b)) = Fin.natAdd n j := Fin.ext (by simp)
      rw [hidx, Fin.append_right]
  let pick : ((Fin n → Bool) → (Fin b → Bool)) → Circuit W_d := fun f =>
    if h : f ∈ S_f then (hex f h).choose else []
  have hpick_mem : ∀ f ∈ S_f, pick f ∈ circuitsUpTo W_d G S_d := fun f hf => by
    simp only [pick, hf, ↓reduceDIte]; exact (hex f hf).choose_spec.1
  have hpick_inj : Set.InjOn pick S_f := fun f₁ hf₁ f₂ hf₂ heq => by
    have hf₁' : f₁ ∈ S_f := Finset.mem_coe.mp hf₁
    have hf₂' : f₂ ∈ S_f := Finset.mem_coe.mp hf₂
    have h1 : Determines (pick f₁) f₁ := by
      simp only [pick, hf₁', ↓reduceDIte]; exact (hex f₁ hf₁').choose_spec.2
    have h2 : Determines (pick f₁) f₂ := by
      rw [heq]; simp only [pick, hf₂', ↓reduceDIte]; exact (hex f₂ hf₂').choose_spec.2
    funext x j
    obtain ⟨⟨z, hz⟩, hall1⟩ := h1 x
    have hall2 := (h2 x).2
    exact (hall1 z hz j).symm.trans (hall2 z hz j)
  calc S_f.card = (S_f.image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
    _ ≤ (circuitsUpTo W_d G S_d).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hpick_mem)
    _ ≤ (S_d + 1) * (G.card * W_d ^ k) ^ S_d :=
        card_circuitsUpTo_le W_d k G hGne (by omega) hG S_d

/-- Partial-function version of `lem:lower_bound_depth_2` on a fixed effective support `X`. -/
theorem lem_lower_bound_partial_depth_2 {n b m k : ℕ} (hnb : 1 ≤ n + b) (hk : 2 ≤ k)
    (G : Finset (Σ r, Gate r)) (hGne : G.Nonempty) (hG : ∀ g ∈ G, 1 ≤ g.1 ∧ g.1 ≤ k)
    (X : Finset (Fin n → Bool))
    (F : Finset ((Fin n → Bool) → (Fin b → Option Bool)))
    (hF : ∀ f ∈ F, IsPartialBooleanFun X f) (d : ℕ) :
    let W_d := n + b + min m (b * k ^ d)
    let S_d := b * ((k ^ d - 1) / (k - 1))
    (F.filter (fun f => optPartialDepth G X f m ≤ (d : ENat))).card ≤
      (S_d + 1) * (G.card * W_d ^ k) ^ S_d := by
  classical
  intro W_d S_d
  let m' := min m (b * k ^ d)
  let S_f := F.filter (fun f => optPartialDepth G X f m ≤ (d : ENat))
  let T : Finset (Fin (n + b + m)) := Finset.univ.filter (fun q => n ≤ q.val ∧ q.val < n + b)
  have hT_card : T.card = b := card_filter_band n b m
  let DeterminesP (C' : Circuit W_d) (f : (Fin n → Bool) → (Fin b → Option Bool)) : Prop :=
    ∀ x ∈ X,
      (∃ z : Fin W_d → Bool,
        (Circuit.eval C' (ket (padZero (n + b) m' (Fin.append x (fun _ => false))))).ofLp z ≠ 0) ∧
      ∀ z : Fin W_d → Bool,
        (Circuit.eval C' (ket (padZero (n + b) m' (Fin.append x (fun _ => false))))).ofLp z ≠ 0 →
        ∀ j : Fin b, z ⟨n + j.val, by omega⟩ = (f x j).getD false
  have hex : ∀ f ∈ S_f, ∃ C' ∈ circuitsUpTo W_d G S_d, DeterminesP C' f := by
    intro f hf
    obtain ⟨C, hOver, hImpl, hdC⟩ :=
      (hasPartialDepthAtMost_iff G X f m d).mp
        ((optPartialDepth_le_iff G X f m d).mp (Finset.mem_filter.mp hf).2)
    obtain ⟨C_cone, C_rest, hcone_sub, hcone_len, hcone_wires, hrest_disj, hmat_split⟩ :=
      exists_lightCone_split hk C (fun g hg => hG _ (hOver g hg)) hdC T
    rw [hT_card] at hcone_len hcone_wires
    have hAcard : ((circuitWires C_cone).filter (fun q => n + b ≤ q.val)).card ≤ m' := by
      have h1 : ((circuitWires C_cone).filter (fun q => n + b ≤ q.val)).card ≤ m := by
        have hsub : (circuitWires C_cone).filter (fun q => n + b ≤ q.val) ⊆
            Finset.univ.filter (fun q : Fin (n + b + m) => n + b ≤ q.val) :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        exact (Finset.card_le_card hsub).trans (card_filter_ge_add (n + b) m).le
      exact le_min h1 ((Finset.card_filter_le _ _).trans hcone_wires)
    obtain ⟨e, he_fix, he_cov⟩ :=
      exists_data_fixing_emb (D := n + b) (m := m) (m' := m') (Nat.min_le_left _ _)
        (circuitWires C_cone) hAcard
    obtain ⟨C', hmap, hlen', hOver'⟩ := exists_pullback_circuit e C_cone he_cov
    have hcone_Over : Circuit.IsOver (G : Set (Σ r, Gate r)) C_cone :=
      fun g hg => hOver g (hcone_sub g hg)
    refine ⟨C', mem_circuitsUpTo.mpr ⟨hOver' _ hcone_Over, by omega⟩, fun x hx => ?_⟩
    have hact : Circuit.eval (C_cone ++ C_rest)
        (ket (padZero (n + b) m (Fin.append x (fun _ => false)))) =
        ket (padZero (n + b) m (Fin.append x (fun j => (f x j).getD false))) := by
      have h0 := (implementsPartialBooleanOracle_iff X f C).mp hImpl x hx (fun _ => false)
      have hfx : (fun j : Fin b => xor false ((f x j).getD false)) =
          fun j => (f x j).getD false := by funext j; simp
      rw [hfx] at h0
      simpa [Circuit.eval, hmat_split] using h0
    obtain ⟨⟨Z0, hZ0⟩, hsup⟩ := lightCone_support_agrees C_cone C_rest T hrest_disj _ _ hact
    have hcomp_pad : padZero (n + b) m (Fin.append x (fun _ => false)) ∘ e =
        padZero (n + b) m' (Fin.append x (fun _ => false)) := by
      funext j
      simp only [Function.comp_apply, padZero_apply]
      by_cases hj : j.val < n + b
      · have hej : e j = ⟨j.val, by omega⟩ := by simpa using he_fix ⟨j.val, hj⟩
        simp [hej, hj]
      · have hge : ¬ (e j).val < n + b := fun hlt => by
          have heq : e ⟨(e j).val, by omega⟩ = e j := by simpa using he_fix ⟨(e j).val, hlt⟩
          have hv := congrArg Fin.val (e.injective heq); dsimp at hv; omega
        simp [hj, hge]
    constructor
    · refine ⟨Z0 ∘ e, ?_⟩
      rw [← hmap, Circuit.eval_ket_apply, Circuit.matrix_mapWires] at hZ0
      split_ifs at hZ0 with hAg
      · rwa [Circuit.eval_ket_apply, ← hcomp_pad]
      · exact absurd rfl hZ0
    · intro z hz j
      let Z : Fin (n + b + m) → Bool :=
        glue e z (padZero (n + b) m (Fin.append x (fun _ => false)))
      have hZ_nz : (Circuit.eval C_cone
          (ket (padZero (n + b) m (Fin.append x (fun _ => false))))).ofLp Z ≠ 0 := by
        rw [← hmap, Circuit.eval_ket_apply, Circuit.matrix_mapWires,
          ite_eq_left (agreeOff_glue e z _), glue_comp, hcomp_pad, ← Circuit.eval_ket_apply]
        exact hz
      have hqT : (⟨n + j.val, by omega⟩ : Fin (n + b + m)) ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      have hZq := hsup Z hZ_nz ⟨n + j.val, by omega⟩ hqT
      have hej : e ⟨n + j.val, by omega⟩ = ⟨n + j.val, by omega⟩ :=
        he_fix ⟨n + j.val, by omega⟩
      have hZval : Z ⟨n + j.val, by omega⟩ = z ⟨n + j.val, by omega⟩ := by
        dsimp only [Z]; rw [← hej, glue_apply_emb]
      rw [← hZval, hZq, padZero_apply, dite_eq_left (by dsimp; omega)]
      have hidx : (⟨n + j.val, by omega⟩ : Fin (n + b)) = Fin.natAdd n j := Fin.ext (by simp)
      rw [hidx, Fin.append_right]
  let pick : ((Fin n → Bool) → (Fin b → Option Bool)) → Circuit W_d := fun f =>
    if h : f ∈ S_f then (hex f h).choose else []
  have hpick_mem : ∀ f ∈ S_f, pick f ∈ circuitsUpTo W_d G S_d := fun f hf => by
    simp only [pick, hf, ↓reduceDIte]; exact (hex f hf).choose_spec.1
  have hpick_inj : Set.InjOn pick S_f := fun f₁ hf₁ f₂ hf₂ heq => by
    have hf₁' : f₁ ∈ S_f := Finset.mem_coe.mp hf₁
    have hf₂' : f₂ ∈ S_f := Finset.mem_coe.mp hf₂
    have h1 : DeterminesP (pick f₁) f₁ := by
      simp only [pick, hf₁', ↓reduceDIte]; exact (hex f₁ hf₁').choose_spec.2
    have h2 : DeterminesP (pick f₁) f₂ := by
      rw [heq]; simp only [pick, hf₂', ↓reduceDIte]; exact (hex f₂ hf₂').choose_spec.2
    have hp1 := (isPartialBooleanFun_iff X f₁).mp (hF f₁ (Finset.mem_filter.mp hf₁').1)
    have hp2 := (isPartialBooleanFun_iff X f₂).mp (hF f₂ (Finset.mem_filter.mp hf₂').1)
    funext x j
    by_cases hx : x ∈ X
    · obtain ⟨⟨z, hz⟩, hall1⟩ := h1 x hx
      have hget : (f₁ x j).getD false = (f₂ x j).getD false :=
        (hall1 z hz j).symm.trans ((h2 x hx).2 z hz j)
      have hs1 := hp1.1 x hx j
      have hs2 := hp2.1 x hx j
      cases h1j : f₁ x j <;> cases h2j : f₂ x j <;> simp_all
    · rw [hp1.2 x hx j, hp2.2 x hx j]
  calc S_f.card = (S_f.image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
    _ ≤ (circuitsUpTo W_d G S_d).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hpick_mem)
    _ ≤ (S_d + 1) * (G.card * W_d ^ k) ^ S_d :=
        card_circuitsUpTo_le W_d k G hGne (by omega) hG S_d

/-- **Lemma (`lem:lower_bound_depth_2`, Part 2, `main.tex:221-222`)**:
Probability form of the causal light-cone depth lower bound. -/
theorem lem_lower_bound_depth_2_prob {n b m k : ℕ} (hnb : 1 ≤ n + b) (hk : 2 ≤ k)
    (G : Finset (Σ r, Gate r)) (hGne : G.Nonempty) (hG : ∀ g ∈ G, 1 ≤ g.1 ∧ g.1 ≤ k)
    (F : Finset ((Fin n → Bool) → (Fin b → Bool))) (hF : 1 ≤ F.card) (d : ℕ) {ε : ℝ}
    (hle : ((b * ((k ^ d - 1) / (k - 1)) + 1 : ℕ) : ℝ) *
        ((G.card : ℝ) * ((n + b + min m (b * k ^ d) : ℕ) : ℝ) ^ k) ^
          (b * ((k ^ d - 1) / (k - 1))) ≤ (F.card : ℝ) ^ (1 - ε)) :
    ((F.filter (fun f => optDepth G f m ≤ (d : ENat))).card : ℝ) / F.card ≤
      (2 : ℝ) ^ (-ε * Real.logb 2 F.card) := by
  have hFpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hF
  have hcount : ((F.filter (fun f => optDepth G f m ≤ (d : ENat))).card : ℝ) ≤
      (F.card : ℝ) ^ (1 - ε) := by
    have h1 : ((F.filter (fun f => optDepth G f m ≤ (d : ENat))).card : ℝ) ≤
        ((b * ((k ^ d - 1) / (k - 1)) + 1 : ℕ) : ℝ) *
          ((G.card : ℝ) * ((n + b + min m (b * k ^ d) : ℕ) : ℝ) ^ k) ^
            (b * ((k ^ d - 1) / (k - 1))) := by
      exact_mod_cast lem_lower_bound_depth_2 hnb hk G hGne hG F d
    exact h1.trans hle
  rw [div_le_iff₀ hFpos]
  calc ((F.filter (fun f => optDepth G f m ≤ (d : ENat))).card : ℝ)
      ≤ (F.card : ℝ) ^ (1 - ε) := hcount
    _ = ((2 : ℝ) ^ Real.logb 2 F.card) ^ (1 - ε) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hFpos]
    _ = (2 : ℝ) ^ (-ε * Real.logb 2 F.card) * (2 : ℝ) ^ Real.logb 2 F.card := by
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
    _ = (2 : ℝ) ^ (-ε * Real.logb 2 F.card) * (F.card : ℝ) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hFpos]

/-! ### Section 3.2: Lower bounds for general, partial, and sparse Boolean oracles -/

/-- Elementary binomial lower bound: `d ^ d * Nat.choose N d ≥ N ^ d` whenever `d ≤ N`. -/
theorem pow_le_pow_mul_choose {N d : ℕ} (hdN : d ≤ N) :
    N ^ d ≤ d ^ d * Nat.choose N d := by
  have hdesc : ∀ r : ℕ, r ≤ d →
      N ^ r * (∏ i ∈ Finset.range r, (d - i)) ≤
        d ^ r * (∏ i ∈ Finset.range r, (N - i)) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_succ, Finset.prod_range_succ, Finset.prod_range_succ]
      have hstep : N * (d - r) ≤ d * (N - r) := by
        have h1 : r ≤ d := by omega
        have h2 : r ≤ N := by omega
        zify [h1, h2]
        have : (d : ℤ) ≤ (N : ℤ) := by exact_mod_cast hdN
        nlinarith
      calc N ^ r * N * ((∏ i ∈ Finset.range r, (d - i)) * (d - r))
          = (N ^ r * ∏ i ∈ Finset.range r, (d - i)) * (N * (d - r)) := by ring
        _ ≤ (d ^ r * ∏ i ∈ Finset.range r, (N - i)) * (d * (N - r)) :=
            Nat.mul_le_mul (ih (by omega)) hstep
        _ = d ^ r * d * ((∏ i ∈ Finset.range r, (N - i)) * (N - r)) := by ring
  have hprod_d : ∏ i ∈ Finset.range d, (d - i) = d.factorial := by
    clear hdN hdesc
    induction d with
    | zero => simp
    | succ d' ih =>
      rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ]
      have : ∀ i ∈ Finset.range d', d' + 1 - (i + 1) = d' - i := fun i _ => by omega
      rw [Finset.prod_congr rfl this, ih, mul_comm]
  have hprod_N : ∏ i ∈ Finset.range d, (N - i) = N.descFactorial d := by
    clear hdN hdesc hprod_d
    induction d with
    | zero => simp
    | succ d' ih =>
      rw [Finset.prod_range_succ, Nat.descFactorial_succ, ih, mul_comm]
  have hmain := hdesc d le_rfl
  rw [hprod_d, hprod_N, Nat.descFactorial_eq_factorial_mul_choose] at hmain
  have hfac_pos : 0 < d.factorial := Nat.factorial_pos d
  have hcancel : N ^ d * d.factorial ≤ (d ^ d * Nat.choose N d) * d.factorial := by
    linarith [hmain]
  exact Nat.le_of_mul_le_mul_right hcancel hfac_pos

/-- Helper: light-cone counting bound implies `card / |F| ≤ 2 ^ (-H / 2)` whenever
`b * k ^ d * (1 + log₂ |G| + k * log₂ (n + b + b * k ^ d)) ≤ H / 2`. -/
theorem lightCone_prob_half {n b m k : ℕ} (hk : 2 ≤ k)
    (G : Finset (Σ r, Gate r)) (hGne : G.Nonempty)
    {M c d : ℕ} (hM : 2 ≤ M)
    (hcount : c ≤ (b * ((k ^ d - 1) / (k - 1)) + 1) *
        (G.card * (n + b + min m (b * k ^ d)) ^ k) ^ (b * ((k ^ d - 1) / (k - 1))))
    (hbound : ((b * k ^ d : ℕ) : ℝ) *
        (1 + Real.logb 2 G.card + (k : ℝ) * Real.logb 2 (n + b + b * k ^ d : ℕ)) ≤
      (1 / 2 : ℝ) * Real.logb 2 M)
    (hnb : 1 ≤ n + b) :
    (c : ℝ) / M ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * Real.logb 2 M) := by
  let S_d := b * ((k ^ d - 1) / (k - 1))
  have hSd_le : S_d ≤ b * k ^ d := by
    have : (k ^ d - 1) / (k - 1) ≤ k ^ d := by
      have hk1 : 1 ≤ k - 1 := by omega
      exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    exact Nat.mul_le_mul_left b this
  have hW_ge : (1 : ℝ) ≤ ((n + b + b * k ^ d : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ n + b + b * k ^ d)
  have hW_le : ((n + b + min m (b * k ^ d) : ℕ) : ℝ) ≤ ((n + b + b * k ^ d : ℕ) : ℝ) := by
    exact_mod_cast (show n + b + min m (b * k ^ d) ≤ n + b + b * k ^ d by omega)
  have hcountR : (c : ℝ) ≤
      ((S_d + 1 : ℕ) : ℝ) * ((G.card : ℝ) * ((n + b + b * k ^ d : ℕ) : ℝ) ^ k) ^ S_d := by
    have hc1 : (c : ℝ) ≤ ((S_d + 1 : ℕ) : ℝ) *
        ((G.card : ℝ) * ((n + b + min m (b * k ^ d) : ℕ) : ℝ) ^ k) ^ S_d := by
      exact_mod_cast hcount
    refine hc1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le k)
        (Nat.cast_nonneg _)) S_d
  have hlogG : 0 ≤ Real.logb 2 G.card :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hGne.card_pos)
  have hlogW : 0 ≤ Real.logb 2 (n + b + b * k ^ d : ℕ) := Real.logb_nonneg (by norm_num) hW_ge
  have hden_pos : (0 : ℝ) < 1 + Real.logb 2 G.card +
      (k : ℝ) * Real.logb 2 (n + b + b * k ^ d : ℕ) := by positivity
  have hSd_bound : (S_d : ℝ) ≤
      ((1 - (1 / 2 : ℝ)) * Real.logb 2 M) /
        (1 + Real.logb 2 G.card + (k : ℝ) * Real.logb 2 (n + b + b * k ^ d : ℕ)) := by
    rw [le_div_iff₀ hden_pos]
    have h1 : (S_d : ℝ) ≤ ((b * k ^ d : ℕ) : ℝ) := by exact_mod_cast hSd_le
    calc (S_d : ℝ) * (1 + Real.logb 2 G.card + (k : ℝ) * Real.logb 2 (n + b + b * k ^ d : ℕ))
        ≤ ((b * k ^ d : ℕ) : ℝ) *
            (1 + Real.logb 2 G.card + (k : ℝ) * Real.logb 2 (n + b + b * k ^ d : ℕ)) :=
          mul_le_mul_of_nonneg_right h1 hden_pos.le
      _ ≤ (1 / 2 : ℝ) * Real.logb 2 M := hbound
      _ = (1 - (1 / 2 : ℝ)) * Real.logb 2 M := by ring
  exact prob_bound_of_count_le hM hGne.card_pos hW_ge (by norm_num) (by norm_num) hcountR hSd_bound

/-- Elementary bound: `1 / 2 ≤ Real.log 2`, proved directly from `Real.log_le_sub_one_of_pos`. -/
private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h1
  linarith

/-- Arithmetic core for the light-cone branch of `thm_lower_bound_general`. -/
private theorem general_cone_bound {k n b d Gcard : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hb : 1 ≤ b)
    (hG : 1 ≤ Gcard)
    (hr : 1 ≤ ((n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b)) /
        (2 * Real.logb 2 k * (8 + (1 + Real.logb 2 Gcard) + 4 * (k : ℝ))))
    (hd : (d : ℝ) ≤ ((n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b)) /
        (2 * Real.logb 2 k * (8 + (1 + Real.logb 2 Gcard) + 4 * (k : ℝ)))) :
    ((b * k ^ d : ℕ) : ℝ) *
        (1 + Real.logb 2 Gcard + (k : ℝ) * Real.logb 2 ((n + b + b * k ^ d : ℕ) : ℝ)) ≤
      (1 / 2 : ℝ) * ((b : ℝ) * (2 : ℝ) ^ n) := by
  set A : ℝ := 1 + Real.logb 2 Gcard
  set L_k : ℝ := Real.logb 2 k
  have hA_ge : (1 : ℝ) ≤ A := by
    have : 0 ≤ Real.logb 2 Gcard := Real.logb_nonneg (by norm_num) (by exact_mod_cast hG)
    linarith
  have hLk_ge : (1 : ℝ) ≤ L_k := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < k))]
    norm_num; exact_mod_cast hk
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hlogb_nn : 0 ≤ Real.logb 2 b := Real.logb_nonneg (by norm_num) (by exact_mod_cast hb)
  have hnb_pos : (1 : ℝ) ≤ (n : ℝ) + Real.logb 2 b := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hdLk : (d : ℝ) * L_k ≤
      ((n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b)) / (2 * (8 + A + 4 * (k : ℝ))) := by
    have h1 : (d : ℝ) * L_k ≤
        ((n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b)) /
          (2 * L_k * (8 + A + 4 * (k : ℝ))) * L_k :=
      mul_le_mul_of_nonneg_right hd (by linarith)
    have hrL : ((n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b)) /
          (2 * L_k * (8 + A + 4 * (k : ℝ))) * L_k =
        ((n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b)) / (2 * (8 + A + 4 * (k : ℝ))) := by
      have hLk_ne : L_k ≠ 0 := by linarith
      field_simp [hLk_ne]
    linarith
  have hgap_ge : 2 * (8 + A + 4 * (k : ℝ)) ≤
      (n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b) := by
    have hpos_d : (0 : ℝ) < 2 * L_k * (8 + A + 4 * (k : ℝ)) := by positivity
    have h2 := (one_le_div hpos_d).mp hr
    nlinarith
  have hkd_eq : ((k ^ d : ℕ) : ℝ) = (2 : ℝ) ^ ((d : ℝ) * L_k) := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [Nat.cast_pow, mul_comm (d : ℝ) L_k, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hkpos, Real.rpow_natCast]
  have hkd_le_half : ((k ^ d : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b)) / 2) := by
    rw [hkd_eq]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (hdLk.trans ?_)
    have : (1 : ℝ) ≤ 8 + A + 4 * (k : ℝ) := by linarith
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hkd_le_2n : ((k ^ d : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) + Real.logb 2 b) :=
      Real.logb_nonneg (by norm_num) hnb_pos
    calc ((k ^ d : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (((n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b)) / 2) := hkd_le_half
      _ ≤ (2 : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ n := Real.rpow_natCast 2 n
  have hW_bound : ((n + b + b * k ^ d : ℕ) : ℝ) ≤ 3 * (b : ℝ) * (2 : ℝ) ^ n := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have h2n1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  have hlogW_le : Real.logb 2 ((n + b + b * k ^ d : ℕ) : ℝ) ≤ 2 + (n : ℝ) + Real.logb 2 b := by
    calc Real.logb 2 ((n + b + b * k ^ d : ℕ) : ℝ)
        ≤ Real.logb 2 (3 * (b : ℝ) * (2 : ℝ) ^ n) :=
          Real.logb_le_logb_of_le (by norm_num)
            (by exact_mod_cast (by omega : 0 < n + b + b * k ^ d)) hW_bound
      _ = Real.logb 2 3 + Real.logb 2 b + Real.logb 2 ((2 : ℝ) ^ n) := by
          rw [Real.logb_mul (by positivity) (by positivity),
            Real.logb_mul (by norm_num) hb_pos.ne']
      _ ≤ 2 + Real.logb 2 b + (n : ℝ) := by
          have h3 : Real.logb 2 3 ≤ 2 := by
            rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          linarith
      _ = 2 + (n : ℝ) + Real.logb 2 b := by ring
  have hfac : A + (k : ℝ) * Real.logb 2 ((n + b + b * k ^ d : ℕ) : ℝ) ≤
      (8 + A + 4 * (k : ℝ)) * ((n : ℝ) + Real.logb 2 b) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hexp_split : 1 + Real.logb 2 (8 + A + 4 * (k : ℝ)) + (d : ℝ) * L_k ≤
      (n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b) := by
    have hC_ge16 : (16 : ℝ) ≤ 8 + A + 4 * (k : ℝ) := by
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hlogC_half : Real.logb 2 (8 + A + 4 * (k : ℝ)) ≤ (8 + A + 4 * (k : ℝ)) / 2 := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
      have h1 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < (8 + A + 4 * (k : ℝ)) / 4 by linarith)
      have h2 : Real.log (8 + A + 4 * (k : ℝ)) =
          Real.log 4 + Real.log ((8 + A + 4 * (k : ℝ)) / 4) := by
        rw [← Real.log_mul (by norm_num) (by linarith)]; ring_nf
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]; norm_num
      rw [Real.logb, div_le_iff₀ (by linarith)]
      nlinarith
    have hd_le_quarter : (d : ℝ) * L_k ≤
        ((n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b)) / 4 :=
      hdLk.trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith))
    linarith
  have hpow_main : 2 * (8 + A + 4 * (k : ℝ)) * ((k ^ d : ℕ) : ℝ) ≤
      (2 : ℝ) ^ n / ((n : ℝ) + Real.logb 2 b) := by
    have h1 : (2 : ℝ) ^ (1 + Real.logb 2 (8 + A + 4 * (k : ℝ)) + (d : ℝ) * L_k) ≤
        (2 : ℝ) ^ ((n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_split
    have hlhs : (2 : ℝ) ^ (1 + Real.logb 2 (8 + A + 4 * (k : ℝ)) + (d : ℝ) * L_k) =
        2 * (8 + A + 4 * (k : ℝ)) * ((k ^ d : ℕ) : ℝ) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity), ← hkd_eq]
    have hrhs : (2 : ℝ) ^ ((n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b)) =
        (2 : ℝ) ^ n / ((n : ℝ) + Real.logb 2 b) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast,
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    linarith
  have hmul_nb : 2 * (8 + A + 4 * (k : ℝ)) * ((k ^ d : ℕ) : ℝ) *
      ((n : ℝ) + Real.logb 2 b) ≤ (2 : ℝ) ^ n :=
    (le_div_iff₀ (by linarith)).mp hpow_main
  rw [Nat.cast_mul]
  calc (b : ℝ) * ((k ^ d : ℕ) : ℝ) *
        (A + (k : ℝ) * Real.logb 2 ((n + b + b * k ^ d : ℕ) : ℝ))
      ≤ (b : ℝ) * ((k ^ d : ℕ) : ℝ) *
          ((8 + A + 4 * (k : ℝ)) * ((n : ℝ) + Real.logb 2 b)) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (1 / 2 : ℝ) * (b : ℝ) *
          (2 * (8 + A + 4 * (k : ℝ)) * ((k ^ d : ℕ) : ℝ) * ((n : ℝ) + Real.logb 2 b)) := by ring
    _ ≤ (1 / 2 : ℝ) * (b : ℝ) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hmul_nb (by positivity)
    _ = (1 / 2 : ℝ) * ((b : ℝ) * (2 : ℝ) ^ n) := by ring

/-- **Theorem (`thm:lower_bound_general`, `main.tex:232-234`)**:
For any fixed nonempty finite gate set `G` of max width `k ≥ 2`, for all `n ≥ 1`, `b ≥ 1`, `m`,
all but a `2 ^ (-Ω(b * 2 ^ n))` fraction of total Boolean functions `{0,1}^n → {0,1}^b` require
size `Ω(b * 2^n / log₂ min(W, b * 2^n))` and depth
`Ω(max(b * 2^n / (W * log₂ W), n - log₂ (n + log₂ b)))`, where `W = n + b + m`. -/
theorem thm_lower_bound_general {k : ℕ} (hk : 2 ≤ k)
    (G : Finset (Σ r, Gate r)) (hGne : G.Nonempty) (hG : ∀ g ∈ G, 1 ≤ g.1 ∧ g.1 ≤ k) :
    ∃ c_frac c_s c_d₁ c_d₂ : ℝ, 0 < c_frac ∧ 0 < c_s ∧ 0 < c_d₁ ∧ 0 < c_d₂ ∧
      ∀ (n b m : ℕ), 1 ≤ n → 1 ≤ b →
        let F : Finset ((Fin n → Bool) → (Fin b → Bool)) := Finset.univ
        let W : ℝ := (n + b + m : ℕ)
        let H : ℝ := (b : ℝ) * (2 : ℝ) ^ n
        let s_lb : ℝ := c_s * H / (1 + Real.logb 2 (min W H))
        let d_lb : ℝ := max (c_d₁ * H / (W * (1 + Real.logb 2 W)))
          (c_d₂ * ((n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b)))
        ((@Finset.filter _ (fun f =>
            (∃ s : ℕ, optSize G f m = s ∧ (s : ℝ) ≤ s_lb) ∨
            (∃ d : ℕ, optDepth G f m = d ∧ (d : ℝ) ≤ d_lb))
            (Classical.decPred _) F).card : ℝ) / F.card ≤
          3 * (2 : ℝ) ^ (-c_frac * H) := by
  classical
  let A : ℝ := 1 + Real.logb 2 G.card
  have hA_ge : (1 : ℝ) ≤ A := by
    have : 0 ≤ Real.logb 2 G.card :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hGne.card_pos)
    linarith
  -- Choose clean explicit positive constants depending only on `G` and `k`.
  have hlog2k_nn : 0 ≤ Real.logb 2 (2 + (k : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 2 + k))
  let c_s : ℝ := 1 / (2 * (A + (k : ℝ) * (2 + Real.logb 2 (2 + k))))
  let c_d₁ : ℝ := 1 / (2 * (A + (k : ℝ)))
  let L_k : ℝ := Real.logb 2 k
  have hLk_ge : (1 : ℝ) ≤ L_k := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < k))]
    norm_num; exact_mod_cast hk
  let c_d₂ : ℝ := 1 / (2 * L_k * (8 + A + 4 * (k : ℝ)))
  have hcs_pos : (0 : ℝ) < c_s := by positivity
  refine ⟨1 / 2, c_s, c_d₁, c_d₂, by norm_num, hcs_pos, by positivity, by positivity,
    fun n b m hn hb => ?_⟩
  intro F W H s_lb d_lb
  have hFcard : F.card = 2 ^ (b * 2 ^ n) := by
    simp only [F, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul, mul_comm]
  have hF_ge2 : 2 ≤ F.card := by
    rw [hFcard]
    have : 2 ≤ b * 2 ^ n := by
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      nlinarith
    exact le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) this)
  have hH_eq : Real.logb 2 F.card = H := by
    rw [hFcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one]
    dsimp only [H]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hH_ge2 : (2 : ℝ) ≤ H := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    nlinarith
  have hW_ge2 : (2 : ℝ) ≤ W := by
    dsimp only [W]
    exact_mod_cast (by omega : 2 ≤ n + b + m)
  -- Union bound of 3 events: size ≤ s_lb, depth ≤ d_lb₁, depth ≤ d_lb₂.
  let E_s := F.filter (fun f => ∃ s : ℕ, optSize G f m = s ∧ (s : ℝ) ≤ s_lb)
  let E_d1 := F.filter (fun f => ∃ d : ℕ, optDepth G f m = d ∧
    (d : ℝ) ≤ c_d₁ * H / (W * (1 + Real.logb 2 W)))
  let E_d2 := F.filter (fun f => ∃ d : ℕ, optDepth G f m = d ∧
    (d : ℝ) ≤ c_d₂ * ((n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b)))
  have hunion : F.filter (fun f =>
        (∃ s : ℕ, optSize G f m = s ∧ (s : ℝ) ≤ s_lb) ∨
        (∃ d : ℕ, optDepth G f m = d ∧ (d : ℝ) ≤ d_lb)) ⊆ E_s ∪ (E_d1 ∪ E_d2) := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfF, hs | ⟨d, hd, hdle⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfF, hs⟩)
    · rcases le_max_iff.mp hdle with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hfF, d, hd, h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hfF, d, hd, h2⟩))
  -- 1. Size event via `lem_lower_bound_size_prob` (`ε = 1/2`):
  have hEs : (E_s.card : ℝ) / F.card ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) := by
    have hprob := lem_lower_bound_size_prob (n := n) (b := b) (m := m) (by omega)
      G hGne hG F hF_ge2 (ε := 1 / 2) (by norm_num) (by norm_num)
    rw [hH_eq] at hprob
    refine (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans hprob
    exact_mod_cast Finset.card_le_card (fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfF, s, hs, hsle⟩
      refine Finset.mem_filter.mpr ⟨hfF, s, hs, hsle.trans ?_⟩
      -- Compare `s_lb` with `(1/2) H / (A + k log₂ W_H)`:
      -- `W_H = n + b + min(m, k H) ≤ (2 + k) * min(W, H)` since `n + b ≤ 2 * H` and `n + b ≤ W`!
      have hn_le_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        have h : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self)
        exact_mod_cast h
      have hnb_le_2H : (n + b : ℝ) ≤ 2 * H := by
        have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      have hWH_le : (n + b : ℝ) + min (m : ℝ) ((k : ℝ) * H) ≤ (2 + (k : ℝ)) * min W H := by
        rcases le_total W H with hWH | hHW
        · rw [min_eq_left hWH]
          have h1 : min (m : ℝ) ((k : ℝ) * H) ≤ (m : ℝ) := min_le_left _ _
          have hW_eq : (n + b : ℝ) + (m : ℝ) = W := by simp [W]
          have hW0 : 0 ≤ W := by linarith
          nlinarith
        · rw [min_eq_right hHW]
          have h1 : min (m : ℝ) ((k : ℝ) * H) ≤ (k : ℝ) * H := min_le_right _ _
          linarith
      have hmin_ge1 : (1 : ℝ) ≤ min W H := le_min (by linarith) (by linarith)
      have hWH_ge1 : (1 : ℝ) ≤ (n + b : ℝ) + min (m : ℝ) ((k : ℝ) * H) := by
        have : (0 : ℝ) ≤ min (m : ℝ) ((k : ℝ) * H) := le_min (Nat.cast_nonneg _) (by positivity)
        have : (1 : ℝ) ≤ (n + b : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + b)
        linarith
      have hlog_WH : Real.logb 2 ((n + b : ℝ) + min (m : ℝ) ((k : ℝ) * H)) ≤
          Real.logb 2 (2 + (k : ℝ)) + Real.logb 2 (min W H) := by
        calc Real.logb 2 ((n + b : ℝ) + min (m : ℝ) ((k : ℝ) * H))
            ≤ Real.logb 2 ((2 + (k : ℝ)) * min W H) :=
              Real.logb_le_logb_of_le (by norm_num) (by linarith) hWH_le
          _ = Real.logb 2 (2 + (k : ℝ)) + Real.logb 2 (min W H) :=
              Real.logb_mul (by positivity) (by linarith)
      have hlog_min_nn : 0 ≤ Real.logb 2 (min W H) := Real.logb_nonneg (by norm_num) hmin_ge1
      have hlog_WH_nn : 0 ≤ Real.logb 2 ((n + b : ℝ) + min (m : ℝ) ((k : ℝ) * H)) :=
        Real.logb_nonneg (by norm_num) hWH_ge1
      have hden_cmp : A + (k : ℝ) * Real.logb 2 ((n + b : ℝ) + min (m : ℝ) ((k : ℝ) * H)) ≤
          (A + (k : ℝ) * (2 + Real.logb 2 (2 + k))) * (1 + Real.logb 2 (min W H)) := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h1 : A + (k : ℝ) * Real.logb 2 ((n + b : ℝ) + min (m : ℝ) ((k : ℝ) * H)) ≤
            A + (k : ℝ) * (Real.logb 2 (2 + (k : ℝ)) + Real.logb 2 (min W H)) := by
          gcongr
        have h2 : 0 ≤ (A + (k : ℝ) * (1 + Real.logb 2 (2 + k))) * Real.logb 2 (min W H) := by
          positivity
        nlinarith
      have hden1_pos : (0 : ℝ) < 1 + Real.logb 2 (min W H) := by linarith
      have hden2_pos : (0 : ℝ) <
          A + (k : ℝ) * Real.logb 2 ((n + b : ℝ) + min (m : ℝ) ((k : ℝ) * H)) := by
        positivity
      rw [show (↑(n + b) : ℝ) = (n + b : ℝ) by push_cast; rfl]
      change c_s * H / (1 + Real.logb 2 (min W H)) ≤
        (1 - (1 / 2 : ℝ)) * H /
          (A + (k : ℝ) * Real.logb 2 ((n + b : ℝ) + min (m : ℝ) ((k : ℝ) * H)))
      rw [div_le_div_iff₀ hden1_pos hden2_pos]
      have hcs_eq : c_s * (2 * (A + (k : ℝ) * (2 + Real.logb 2 (2 + k)))) = 1 := by
        dsimp only [c_s]; field_simp
      have hcsH_nn : 0 ≤ c_s * H := by positivity
      have hmul := mul_le_mul_of_nonneg_left hden_cmp hcsH_nn
      have hcancel : c_s * H * ((A + (k : ℝ) * (2 + Real.logb 2 (2 + k))) *
          (1 + Real.logb 2 (min W H))) = (1 - (1 / 2 : ℝ)) * H * (1 + Real.logb 2 (min W H)) := by
        linear_combination (1 / 2 : ℝ) * H * (1 + Real.logb 2 (min W H)) * hcs_eq
      linarith)
  -- 2. Width-based depth event via `lem_lower_bound_depth_1_prob` (`ε = 1/2`):
  have hEd1 : (E_d1.card : ℝ) / F.card ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) := by
    have hprob := lem_lower_bound_depth_1_prob (n := n) (b := b) (m := m) (by omega)
      G hGne hG F hF_ge2 (ε := 1 / 2) (by norm_num) (by norm_num)
    rw [hH_eq] at hprob
    refine (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans hprob
    exact_mod_cast Finset.card_le_card (fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfF, d, hd, hdle⟩
      refine Finset.mem_filter.mpr ⟨hfF, d, hd, hdle.trans ?_⟩
      have hlogW_nn : 0 ≤ Real.logb 2 W := Real.logb_nonneg (by norm_num) (by linarith)
      have hden1 : (0 : ℝ) < W * (1 + Real.logb 2 W) := by positivity
      have hden2 : (0 : ℝ) < W * (A + (k : ℝ) * Real.logb 2 W) := by positivity
      change c_d₁ * H / (W * (1 + Real.logb 2 W)) ≤
        (1 - (1 / 2 : ℝ)) * H / (W * (A + (k : ℝ) * Real.logb 2 W))
      rw [div_le_div_iff₀ hden1 hden2]
      have hcd1 : c_d₁ * (2 * (A + (k : ℝ))) = 1 := by dsimp only [c_d₁]; field_simp
      have hden_le : A + (k : ℝ) * Real.logb 2 W ≤ (A + (k : ℝ)) * (1 + Real.logb 2 W) := by
        nlinarith
      have hcd1_nn : 0 ≤ c_d₁ := by dsimp only [c_d₁]; positivity
      have hHW_nn : 0 ≤ c_d₁ * H * W := by positivity
      have hmul := mul_le_mul_of_nonneg_left hden_le hHW_nn
      have hcancel : c_d₁ * H * W * ((A + (k : ℝ)) * (1 + Real.logb 2 W)) =
          (1 - (1 / 2 : ℝ)) * H * (W * (1 + Real.logb 2 W)) := by
        linear_combination (1 / 2 : ℝ) * H * W * (1 + Real.logb 2 W) * hcd1
      linarith)
  -- 3. Causal light-cone depth event via `lem_lower_bound_depth_2`:
  have hEd2 : (E_d2.card : ℝ) / F.card ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) := by
    let r : ℝ := c_d₂ * ((n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b))
    by_cases hr : r < 1
    · -- Only `d = 0` can satisfy `(d : ℝ) ≤ r < 1`!
      have hsub0 : E_d2 ⊆ F.filter (fun f => optDepth G f m ≤ (0 : ENat)) := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfF, d, hd, hdle⟩
        have hd0 : d = 0 := by
          have : (d : ℝ) < 1 := lt_of_le_of_lt hdle hr
          exact Nat.lt_one_iff.mp (by exact_mod_cast this)
        exact Finset.mem_filter.mpr ⟨hfF, by rw [hd, hd0]; exact le_rfl⟩
      have hcard0 : E_d2.card ≤ 1 := by
        have h := (Finset.card_le_card hsub0).trans
          (lem_lower_bound_depth_2 (n := n) (b := b) (m := m) (by omega) hk G hGne hG F 0)
        simpa using h
      have hFpos : (0 : ℝ) < (F.card : ℝ) := by positivity
      rw [div_le_iff₀ hFpos]
      have h1 : (E_d2.card : ℝ) ≤ 1 := by exact_mod_cast hcard0
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) * (F.card : ℝ) := by
        have hFrw : (F.card : ℝ) = (2 : ℝ) ^ H := by
          rw [← hH_eq, Real.rpow_logb (by norm_num) (by norm_num) hFpos]
        rw [hFrw, ← Real.rpow_add (by norm_num)]
        have hexp : 0 ≤ -(1 / 2 : ℝ) * H + H := by linarith
        exact Real.one_le_rpow (by norm_num) hexp
      linarith
    · -- `r ≥ 1`, so let `d := Nat.floor r ≥ 1`.
      push Not at hr
      let d : ℕ := Nat.floor r
      have hd_le : (d : ℝ) ≤ r := Nat.floor_le (by linarith)
      have hsubd : E_d2 ⊆ F.filter (fun f => optDepth G f m ≤ (d : ENat)) := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfF, t, ht, htle⟩
        exact Finset.mem_filter.mpr ⟨hfF, by rw [ht, Nat.cast_le]; exact Nat.le_floor htle⟩
      have hcnt := (Finset.card_le_card hsubd).trans
        (lem_lower_bound_depth_2 (n := n) (b := b) (m := m) (by omega) hk G hGne hG F d)
      rw [← hH_eq]
      refine lightCone_prob_half hk G hGne hF_ge2 hcnt ?_ (by omega)
      rw [hH_eq]
      have hr_eq : r = ((n : ℝ) - Real.logb 2 ((n : ℝ) + Real.logb 2 b)) /
          (2 * Real.logb 2 k * (8 + (1 + Real.logb 2 G.card) + 4 * (k : ℝ))) := by
        dsimp only [r, c_d₂, L_k, A]; ring
      exact general_cone_bound hk hn hb hGne.card_pos (hr_eq ▸ hr) (hr_eq ▸ hd_le)
  -- Combine the 3 bounds via union bound!
  have hcard_u : (F.filter (fun f =>
        (∃ s : ℕ, optSize G f m = s ∧ (s : ℝ) ≤ s_lb) ∨
        (∃ d : ℕ, optDepth G f m = d ∧ (d : ℝ) ≤ d_lb))).card ≤
      E_s.card + E_d1.card + E_d2.card := by
    calc _ ≤ (E_s ∪ (E_d1 ∪ E_d2)).card := Finset.card_le_card hunion
      _ ≤ E_s.card + (E_d1 ∪ E_d2).card := Finset.card_union_le _ _
      _ ≤ E_s.card + (E_d1.card + E_d2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = E_s.card + E_d1.card + E_d2.card := by omega
  have hcard_uR : ((F.filter (fun f =>
        (∃ s : ℕ, optSize G f m = s ∧ (s : ℝ) ≤ s_lb) ∨
        (∃ d : ℕ, optDepth G f m = d ∧ (d : ℝ) ≤ d_lb))).card : ℝ) ≤
      (E_s.card : ℝ) + (E_d1.card : ℝ) + (E_d2.card : ℝ) := by exact_mod_cast hcard_u
  have hFpos : (0 : ℝ) < (F.card : ℝ) := by positivity
  convert (show ((F.filter (fun f =>
        (∃ s : ℕ, optSize G f m = s ∧ (s : ℝ) ≤ s_lb) ∨
        (∃ d : ℕ, optDepth G f m = d ∧ (d : ℝ) ≤ d_lb))).card : ℝ) / F.card ≤
      3 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) from
    calc ((F.filter _).card : ℝ) / F.card
        ≤ ((E_s.card : ℝ) + (E_d1.card : ℝ) + (E_d2.card : ℝ)) / F.card :=
          div_le_div_of_nonneg_right hcard_uR hFpos.le
      _ = (E_s.card : ℝ) / F.card + (E_d1.card : ℝ) / F.card + (E_d2.card : ℝ) / F.card := by ring
      _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) + (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) +
            (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) := by linarith
      _ = 3 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * H) := by ring) using 2
  congr 2; ext; simp


end Papers.arxiv_2607_28402
