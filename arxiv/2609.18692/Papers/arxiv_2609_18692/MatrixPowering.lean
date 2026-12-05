module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Vinciguerra, "An Operator Approach
   to Register Programs for Catalytic Computing", arXiv:2609.18692,
   https://arxiv.org/abs/2609.18692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18692.MatrixLift
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Catalytic Matrix Powering (**Theorem 5.2**)

This module formalizes **Section 5.2** (**Theorem 5.2**, `thm:catalytic-matrix-powering`)
of Antoine Vinciguerra, *An Operator Approach to Register Programs for Catalytic Computing*
(`arXiv:2609.18692`).
-/

public section

namespace Papers.arxiv_2609_18692

open Matrix MvPolynomial

/-! ### **Theorem 5.2** (`thm:catalytic-matrix-powering`): Sequential catalytic matrix powering -/

/-- Recursive signed Cook–Mertz accumulator on `s₀ + m²` scalar registers (left `s₀` registers
plus right `m²` passive output block `outV`): adds
`sign * (k_tot! : K)⁻¹ • ∑_{S ⊆ Fin k} (-1)^{k - |S|} (W + ∑_{i ∈ S} F_i(A))^{k_tot}`
into `outV` while restoring all other registers. -/
private noncomputable def matProdAccumAux {K : Type*} [Field K] {m s₀ : ℕ}
    (eL : Fin s₀ ↪ Fin (s₀ + m ^ 2))
    (workW outV : Fin m × Fin m ↪ Fin (s₀ + m ^ 2))
    (hdisj : Disjoint (Set.range workW) (Set.range outV))
    (k_tot : ℕ) (C : ℕ → MatrixRegProg K m s₀) :
    ℕ → K → MatrixRegProg K m (s₀ + m ^ 2)
  | 0, sign => addMatPowProg workW outV hdisj (sign * (k_tot.factorial : K)⁻¹) k_tot
  | k + 1, sign =>
      matProdAccumAux eL workW outV hdisj k_tot C k (-sign) ++
      (C k).reindex eL ++
      matProdAccumAux eL workW outV hdisj k_tot C k sign ++
      (C k).inv.reindex eL

private theorem matProdAccumAux_inputCount {K : Type*} [Field K] {m s₀ : ℕ}
    (eL : Fin s₀ ↪ Fin (s₀ + m ^ 2))
    (workW outV : Fin m × Fin m ↪ Fin (s₀ + m ^ 2))
    (hdisj : Disjoint (Set.range workW) (Set.range outV))
    (k_tot : ℕ) (C : ℕ → MatrixRegProg K m s₀) :
    ∀ (k : ℕ) (sign : K),
      (matProdAccumAux eL workW outV hdisj k_tot C k sign).inputCount =
        match k with
        | 0 => 0
        | k + 1 =>
            2 * (matProdAccumAux eL workW outV hdisj k_tot C k sign).inputCount +
              2 * (C k).inputCount := by
  intro k
  induction k with
  | zero => intro sign; exact addMatPowProg_inputCount workW outV hdisj _ k_tot
  | succ k ih =>
    intro sign
    have hsign_indep : ∀ s₁ s₂ : K,
        (matProdAccumAux eL workW outV hdisj k_tot C k s₁).inputCount =
        (matProdAccumAux eL workW outV hdisj k_tot C k s₂).inputCount := by
      clear ih
      induction k with
      | zero => intro s₁ s₂; simp [matProdAccumAux, addMatPowProg_inputCount]
      | succ k ihk =>
        intro s₁ s₂
        simp only [matProdAccumAux, MatrixRegProg.inputCount_append,
          MatrixRegProg.inputCount_reindex, MatrixRegProg.inputCount_inv]
        rw [ihk (-s₁) (-s₂), ihk s₁ s₂]
    simp only [matProdAccumAux, MatrixRegProg.inputCount_append, MatrixRegProg.inputCount_reindex,
      MatrixRegProg.inputCount_inv]
    rw [hsign_indep (-sign) sign]
    ring

private theorem matProdAccumAux_isPassive {K : Type*} [Field K] {m s₀ : ℕ}
    (eL : Fin s₀ ↪ Fin (s₀ + m ^ 2))
    (workW outV : Fin m × Fin m ↪ Fin (s₀ + m ^ 2))
    (hdisj : Disjoint (Set.range workW) (Set.range outV))
    (hdisjLV : Disjoint (Set.range eL) (Set.range outV))
    (k_tot : ℕ) (C : ℕ → MatrixRegProg K m s₀) :
    ∀ (k : ℕ) (sign : K),
      (matProdAccumAux eL workW outV hdisj k_tot C k sign).IsPassive outV := by
  intro k
  induction k with
  | zero => intro sign; exact addMatPowProg_isPassive workW outV hdisj _ k_tot
  | succ k ih =>
    intro sign
    rw [MatrixRegProg.isPassive_iff]
    intro instr hm
    simp only [matProdAccumAux, List.mem_append] at hm
    rcases hm with ((hm | hm) | hm) | hm
    · exact (MatrixRegProg.isPassive_iff ..).mp (ih (-sign)) instr hm
    · exact (MatrixRegProg.isPassive_iff ..).mp
        (MatrixRegProg.isPassive_reindex eL outV hdisjLV (C k)) instr hm
    · exact (MatrixRegProg.isPassive_iff ..).mp (ih sign) instr hm
    · exact (MatrixRegProg.isPassive_iff ..).mp
        (MatrixRegProg.isPassive_reindex eL outV hdisjLV (C k).inv) instr hm

private theorem matProdAccumAux_eval {K : Type*} [Field K] {m s₀ : ℕ}
    (eL : Fin s₀ ↪ Fin (s₀ + m ^ 2))
    (outW₀ : Fin m × Fin m ↪ Fin s₀)
    (outV : Fin m × Fin m ↪ Fin (s₀ + m ^ 2))
    (hdisjLV : Disjoint (Set.range eL) (Set.range outV))
    (k_tot : ℕ) (C : ℕ → MatrixRegProg K m s₀)
    (F : ℕ → Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hC : ∀ i, (C i).CleanlyComputes outW₀ (F i)) :
    let workW : Fin m × Fin m ↪ Fin (s₀ + m ^ 2) := outW₀.trans eL
    have hdisj : Disjoint (Set.range workW) (Set.range outV) := by
      rw [Set.disjoint_left]
      rintro _ ⟨uv₁, rfl⟩ ⟨uv₂, heq⟩
      exact Set.disjoint_left.mp hdisjLV ⟨outW₀ uv₁, rfl⟩ ⟨uv₂, heq⟩
    ∀ (k : ℕ) (sign : K) (A : Matrix (Fin m) (Fin m) K) (st : Fin (s₀ + m ^ 2) → K),
      let W : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => st (workW (i, j))
      let st' := (matProdAccumAux eL workW outV hdisj k_tot C k sign).eval A st
      (∀ uv, st' (outV uv) = st (outV uv) +
        (sign * (k_tot.factorial : K)⁻¹) *
          (∑ S ∈ (Finset.range k).powerset,
            ((-1 : K) ^ (k - S.card)) • (W + ∑ i ∈ S, F i A) ^ k_tot) uv.1 uv.2) ∧
      (∀ idx, idx ∉ Set.range outV → st' idx = st idx) := by
  intro workW hdisj k
  induction k with
  | zero =>
    intro sign A st
    simp only [matProdAccumAux]
    obtain ⟨h1, h2⟩ := addMatPowProg_eval workW outV hdisj (sign * (k_tot.factorial : K)⁻¹)
      k_tot A st
    refine ⟨fun uv => ?_, h2⟩
    simpa [Finset.powerset_empty] using h1 uv
  | succ k ih =>
    intro sign A st
    let W : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => st (workW (i, j))
    simp only [matProdAccumAux, MatrixRegProg.eval_append]
    set st1 := (matProdAccumAux eL workW outV hdisj k_tot C k (-sign)).eval A st
    obtain ⟨h1_out, h1_rest⟩ := ih (-sign) A st
    have hst1_w : ∀ uv, st1 (workW uv) = st (workW uv) := fun uv =>
      h1_rest (workW uv) (fun h => Set.disjoint_left.mp hdisj ⟨uv, rfl⟩ h)
    set st2 := ((C k).reindex eL).eval A st1
    obtain ⟨h2_w, h2_rest⟩ := (MatrixRegProg.cleanlyComputes_iff ..).mp
      (MatrixRegProg.clean_reindex eL (hC k)) A st1
    have hst2_out : ∀ uv, st2 (outV uv) = st1 (outV uv) := fun uv =>
      h2_rest (outV uv) (fun ⟨uv', huv'⟩ => Set.disjoint_left.mp hdisj ⟨uv', huv'⟩ ⟨uv, rfl⟩)
    have hst2_W : (Matrix.of fun i j => st2 (workW (i, j))) = W + F k A := by
      ext i j
      simp only [Matrix.of_apply, Matrix.add_apply, W]
      exact (h2_w (i, j)).trans (by rw [hst1_w (i, j)])
    set st3 := (matProdAccumAux eL workW outV hdisj k_tot C k sign).eval A st2
    obtain ⟨h3_out, h3_rest⟩ := ih sign A st2
    set st4 := ((C k).inv.reindex eL).eval A st3
    obtain ⟨h4_w, h4_rest⟩ := (MatrixRegProg.cleanlyComputes_iff ..).mp
      (MatrixRegProg.clean_reindex eL (MatrixRegProg.clean_inv (hC k))) A st3
    have hst4_out : ∀ uv, st4 (outV uv) = st3 (outV uv) := fun uv =>
      h4_rest (outV uv) (fun ⟨uv', huv'⟩ => Set.disjoint_left.mp hdisj ⟨uv', huv'⟩ ⟨uv, rfl⟩)
    refine ⟨fun uv => ?_, fun idx hidx => ?_⟩
    · have h3_out' : st3 (outV uv) = st2 (outV uv) + sign * (k_tot.factorial : K)⁻¹ *
          (∑ S ∈ (Finset.range k).powerset,
            ((-1 : K) ^ (k - S.card)) •
              ((Matrix.of fun i j => st2 (workW (i, j))) + ∑ i ∈ S, F i A) ^ k_tot)
            uv.1 uv.2 := h3_out uv
      have h1_out' : st1 (outV uv) = st (outV uv) + (-sign) * (k_tot.factorial : K)⁻¹ *
          (∑ S ∈ (Finset.range k).powerset,
            ((-1 : K) ^ (k - S.card)) • (W + ∑ i ∈ S, F i A) ^ k_tot) uv.1 uv.2 := h1_out uv
      rw [hst4_out uv, h3_out', hst2_out uv, h1_out', hst2_W]
      have hsplit :
          (∑ S ∈ (Finset.range (k + 1)).powerset,
            ((-1 : K) ^ (k + 1 - S.card)) • (W + ∑ i ∈ S, F i A) ^ k_tot) =
          -(∑ S ∈ (Finset.range k).powerset,
            ((-1 : K) ^ (k - S.card)) • (W + ∑ i ∈ S, F i A) ^ k_tot) +
          (∑ S ∈ (Finset.range k).powerset,
            ((-1 : K) ^ (k - S.card)) • (W + F k A + ∑ i ∈ S, F i A) ^ k_tot) := by
        rw [Finset.range_add_one, Finset.powerset_insert, Finset.sum_union]
        · congr 1
          · rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun S hS => ?_
            have hle : S.card ≤ k := by
              have := Finset.card_le_card (Finset.mem_powerset.mp hS); simpa using this
            rw [show k + 1 - S.card = (k - S.card) + 1 by omega, pow_succ, mul_neg_one, neg_smul]
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun S hS => ?_
              have hnk : k ∉ S := fun hk' => by
                have := Finset.mem_range.mp (Finset.mem_powerset.mp hS hk'); omega
              have hle : S.card ≤ k := by
                have := Finset.card_le_card (Finset.mem_powerset.mp hS); simpa using this
              rw [Finset.card_insert_of_notMem hnk, Finset.sum_insert hnk,
                show k + 1 - (S.card + 1) = k - S.card by omega, add_assoc,
                add_comm (F k A) (∑ i ∈ S, F i A), ← add_assoc]
            · intro S₁ hS₁ S₂ hS₂ heq
              have h1k : k ∉ S₁ := fun hk' => by
                have := Finset.mem_range.mp (Finset.mem_powerset.mp hS₁ hk'); omega
              have h2k : k ∉ S₂ := fun hk' => by
                have := Finset.mem_range.mp (Finset.mem_powerset.mp hS₂ hk'); omega
              have := congrArg (fun T => T.erase k) heq
              simpa [Finset.erase_insert h1k, Finset.erase_insert h2k] using this
        · rw [Finset.disjoint_left]
          intro S hS1 hS2
          rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
          have := Finset.mem_range.mp (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self k T))
          omega
      rw [hsplit, Matrix.add_apply, Matrix.neg_apply]
      ring
    · by_cases hw : idx ∈ Set.range workW
      · rcases hw with ⟨uv, rfl⟩
        have h4 : st4 (workW uv) = st3 (workW uv) + (-F k A) uv.1 uv.2 := h4_w uv
        have h3 : st3 (workW uv) = st2 (workW uv) := h3_rest (workW uv) hidx
        have h2 : st2 (workW uv) = st1 (workW uv) + F k A uv.1 uv.2 := h2_w uv
        have h1 : st1 (workW uv) = st (workW uv) := h1_rest (workW uv) hidx
        rw [h4, h3, h2, h1]
        simp [Matrix.neg_apply]
      · exact (h4_rest idx hw).trans
          ((h3_rest idx hidx).trans ((h2_rest idx hw).trans (h1_rest idx hidx)))

/-- General-field version of **Theorem 5.2** (`thm:catalytic-matrix-powering`): over any field
`K` of characteristic `0` or characteristic `> max (2 * r - 1) (Nat.log (2 * r - 1) N + 1)`. -/
theorem catalytic_matrix_powering_field {K : Type*} [Field K] {r N m : ℕ}
    (hr : 2 ≤ r) (hN : 1 ≤ N)
    (hchar : ringChar K = 0 ∨ max (2 * r - 1) (Nat.log (2 * r - 1) N + 1) < ringChar K) :
    let δ := 2 * r - 1
    let s := 2 * m ^ 2 + (m ^ 2 + r - 1).choose (r - 1) - 1
    ∃ (outBlock : Fin m × Fin m ↪ Fin s) (P : MatrixRegProg K m s),
      P.IsPassive outBlock ∧
      (P.inputCount : ℝ) ≤ 4 * (δ : ℝ) * (N : ℝ) ^ (Real.log 4 / Real.log (δ : ℝ)) ∧
      P.CleanlyComputes outBlock (fun A => A ^ N) := by
  intro δ s
  have hδ3 : 3 ≤ δ := by dsimp only [δ]; omega
  let ℓ : ℕ := Nat.log δ N
  let k_tot : ℕ := ℓ + 1
  let s₀ : ℕ := m ^ 2 + (m ^ 2 + r - 1).choose (r - 1) - 1
  have hs_eq : s₀ + m ^ 2 = s := by
    dsimp only [s₀, s]
    have hch1 : 1 ≤ (m ^ 2 + r - 1).choose (r - 1) :=
      Nat.choose_pos (by omega)
    omega
  have hchar_δ : ringChar K = 0 ∨ δ < ringChar K := by
    rcases hchar with h0 | hgt
    · exact Or.inl h0
    · exact Or.inr (lt_of_le_of_lt (le_max_left _ _) hgt)
  have hchar_k : ringChar K = 0 ∨ k_tot < ringChar K := by
    rcases hchar with h0 | hgt
    · exact Or.inl h0
    · exact Or.inr (lt_of_le_of_lt (le_max_right _ _) hgt)
  obtain ⟨outG, PG, hPG_pass, hPG_disj, hPG_cnt, hPG_clean⟩ :=
    catalytic_matrix_powering_four_call_aux (K := K) (m := m) hr hchar_δ
  -- Construct two disjoint `m × m` blocks inside `Fin s₀` for base-digit finite differences
  have hs₀_ge : m ^ 2 + m ^ 2 ≤ s₀ := by
    dsimp only [s₀]
    have hch : m ^ 2 + 1 ≤ (m ^ 2 + r - 1).choose (r - 1) := by
      have h1 : m ^ 2 + 1 = (m ^ 2 + 1).choose 1 := by simp
      have h2 : (m ^ 2 + 1).choose 1 ≤ (m ^ 2 + (r - 1)).choose (r - 1) := by
        have hstep : ∀ t : ℕ, 1 ≤ t → m ^ 2 + 1 ≤ (m ^ 2 + t).choose t := by
          intro t ht
          induction t with
          | zero => omega
          | succ t iht =>
            cases t with
            | zero => simp
            | succ t =>
              have hle := iht (by omega)
              rw [show m ^ 2 + (t + 1 + 1) = (m ^ 2 + (t + 1)) + 1 by omega,
                Nat.choose_succ_succ]
              have hpos : 0 ≤ (m ^ 2 + (t + 1)).choose (t + 1 + 1) := Nat.zero_le _
              omega
        rw [Nat.choose_one_right]
        exact hstep (r - 1) (by omega)
      have heq : m ^ 2 + r - 1 = m ^ 2 + (r - 1) := by omega
      rw [heq]; omega
    omega
  let e2 : (Fin m × Fin m) ⊕ (Fin m × Fin m) ↪ Fin s₀ :=
    ((Fintype.equivFinOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← sq])).toEmbedding).trans
      (Fin.castLEEmb hs₀_ge)
  let blockW₀ : Fin m × Fin m ↪ Fin s₀ :=
    ⟨fun uv => e2 (Sum.inl uv), fun _ _ h => Sum.inl.inj (e2.injective h)⟩
  let out₀ : Fin m × Fin m ↪ Fin s₀ :=
    ⟨fun uv => e2 (Sum.inr uv), fun _ _ h => Sum.inr.inj (e2.injective h)⟩
  have hdisj₀ : Disjoint (Set.range blockW₀) (Set.range out₀) := by
    rw [Set.disjoint_left]
    rintro _ ⟨uv₁, rfl⟩ ⟨uv₂, heq⟩
    cases e2.injective heq
  let b : ℕ → ℕ := fun i => N / δ ^ i % δ
  have hb_lt : ∀ i, b i < δ := fun i => Nat.mod_lt _ (by omega)
  have hC_exists : ∀ i : ℕ, ∃ P : MatrixRegProg K m s₀,
      P.inputCount ≤ δ * 4 ^ i ∧
      P.CleanlyComputes out₀ (fun A => A ^ (b i * δ ^ i)) := by
    intro i
    have hbi_char : ringChar K = 0 ∨ b i < ringChar K := by
      rcases hchar_δ with h0 | hgt
      · exact Or.inl h0
      · exact Or.inr (lt_trans (hb_lt i) hgt)
    have hbase : ∃ P₀ : MatrixRegProg K m s₀,
        P₀.inputCount ≤ δ ∧ P₀.CleanlyComputes out₀ (fun A => A ^ b i) :=
      ⟨matFiniteDiffProg blockW₀ out₀ hdisj₀ (b i),
        by rw [matFiniteDiffProg_inputCount]; split_ifs <;> have := hb_lt i <;> omega,
        matFiniteDiffProg_clean blockW₀ out₀ hdisj₀ (b i) hbi_char⟩
    obtain ⟨P₀, hP₀_cnt, hP₀_clean⟩ := hbase
    have hiter : ∀ k : ℕ, ∃ P : MatrixRegProg K m s₀,
        P.inputCount ≤ δ * 4 ^ k ∧
        P.CleanlyComputes out₀ (fun A => A ^ (b i * δ ^ k)) := by
      intro k
      induction k with
      | zero => exact ⟨P₀, by simpa using hP₀_cnt, by simpa using hP₀_clean⟩
      | succ k ih =>
        obtain ⟨Pk, hPk_cnt, hPk_clean⟩ := ih
        refine ⟨matComposeClean outG Pk PG, ?_, ?_⟩
        · rw [matComposeClean_inputCount]
          calc Pk.inputCount * PG.inputCount
              ≤ (δ * 4 ^ k) * 4 := Nat.mul_le_mul hPk_cnt hPG_cnt
            _ = δ * 4 ^ (k + 1) := by ring
        · have hc := matComposeClean_clean hPk_clean hPG_pass hPG_disj hPG_clean
          have hpow : (fun A : Matrix (Fin m) (Fin m) K => (A ^ δ) ^ (b i * δ ^ k)) =
              fun A => A ^ (b i * δ ^ (k + 1)) := by
            funext A; rw [← pow_mul, pow_succ]; congr 1; ring
          rwa [hpow] at hc
    exact hiter i
  choose C hC_cnt hC_clean using hC_exists
  -- Assemble the final program on `s₀ + m² = s` registers
  let eL : Fin s₀ ↪ Fin (s₀ + m ^ 2) := Fin.castAddEmb (m ^ 2)
  let outV : Fin m × Fin m ↪ Fin (s₀ + m ^ 2) :=
    ((Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, ← sq])).toEmbedding).trans (Fin.natAddEmb s₀)
  have hdisjLV : Disjoint (Set.range eL) (Set.range outV) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨uv, heq⟩
    have h1 : (eL i).1 < s₀ := i.2
    have h2 : s₀ ≤ (outV uv).1 := Nat.le_add_right s₀ _
    omega
  let workW : Fin m × Fin m ↪ Fin (s₀ + m ^ 2) := out₀.trans eL
  have hdisjWV : Disjoint (Set.range workW) (Set.range outV) := by
    rw [Set.disjoint_left]
    rintro _ ⟨uv₁, rfl⟩ ⟨uv₂, heq⟩
    exact Set.disjoint_left.mp hdisjLV ⟨out₀ uv₁, rfl⟩ ⟨uv₂, heq⟩
  let Pfinal : MatrixRegProg K m (s₀ + m ^ 2) :=
    matProdAccumAux eL workW outV hdisjWV k_tot C k_tot 1
  have hT_bound : ∀ k : ℕ,
      (matProdAccumAux eL workW outV hdisjWV k_tot C k 1).inputCount + δ * 2 ^ k ≤ δ * 4 ^ k := by
    intro k
    induction k with
    | zero =>
      rw [matProdAccumAux_inputCount]; simp
    | succ k ih =>
      rw [matProdAccumAux_inputCount]
      have hck := hC_cnt k
      have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      nlinarith
  have hq_nat : Pfinal.inputCount ≤ 4 * δ * 4 ^ ℓ := by
    have hm_b := hT_bound k_tot
    have h4m : δ * 4 ^ k_tot = 4 * δ * 4 ^ ℓ := by dsimp only [k_tot]; ring
    dsimp only [Pfinal]; omega
  have hreal_bound : (Pfinal.inputCount : ℝ) ≤
      4 * (δ : ℝ) * (N : ℝ) ^ (Real.log 4 / Real.log (δ : ℝ)) := by
    have hq_r : (Pfinal.inputCount : ℝ) ≤ (4 * δ * 4 ^ ℓ : ℕ) := Nat.cast_le.mpr hq_nat
    push_cast at hq_r
    have hδ_pos : (1 : ℝ) < (δ : ℝ) := by exact_mod_cast (show 1 < δ by omega)
    have hlogδ_pos : 0 < Real.log (δ : ℝ) := Real.log_pos hδ_pos
    have hlog4_pos : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    have hpow_le : (4 : ℝ) ^ ℓ ≤ (N : ℝ) ^ (Real.log 4 / Real.log (δ : ℝ)) := by
      have hδℓ_le : ((δ ^ ℓ : ℕ) : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr (Nat.pow_log_le_self δ (by omega))
      have hδℓ_pos : (0 : ℝ) < ((δ ^ ℓ : ℕ) : ℝ) := by positivity
      have h4_eq : (4 : ℝ) ^ ℓ = (((δ ^ ℓ : ℕ) : ℝ)) ^ (Real.log 4 / Real.log (δ : ℝ)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (δ : ℝ) ℓ, ← Real.rpow_mul (by positivity)]
        rw [show (ℓ : ℝ) * (Real.log 4 / Real.log (δ : ℝ)) =
            (Real.log 4 / Real.log (δ : ℝ)) * (ℓ : ℝ) by ring,
          Real.rpow_mul (by positivity)]
        have hbase_eq : (δ : ℝ) ^ (Real.log 4 / Real.log (δ : ℝ)) = (4 : ℝ) := by
          rw [Real.rpow_def_of_pos (by positivity)]
          rw [mul_div_cancel₀ _ (ne_of_gt hlogδ_pos), Real.exp_log (by norm_num)]
        rw [hbase_eq, Real.rpow_natCast]
      rw [h4_eq]
      exact Real.rpow_le_rpow (le_of_lt hδℓ_pos) hδℓ_le
        (div_nonneg hlog4_pos (le_of_lt hlogδ_pos))
    calc (Pfinal.inputCount : ℝ)
        ≤ 4 * (δ : ℝ) * (4 : ℝ) ^ ℓ := hq_r
      _ ≤ 4 * (δ : ℝ) * (N : ℝ) ^ (Real.log 4 / Real.log (δ : ℝ)) := by gcongr
  have hPfinal_clean : Pfinal.CleanlyComputes outV (fun A => A ^ N) := by
    rw [MatrixRegProg.cleanlyComputes_iff]
    intro A st
    obtain ⟨h1, h2⟩ := matProdAccumAux_eval eL out₀ outV hdisjLV k_tot C
      (fun i A => A ^ (b i * δ ^ i)) hC_clean k_tot 1 A st
    refine ⟨fun uv => ?_, h2⟩
    rw [h1 uv, one_mul]
    let W : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => st (workW (i, j))
    have hcm := noncomm_cook_mertz (R := Matrix (Fin m) (Fin m) K) k_tot W A
      (fun i : Fin k_tot => b i.1 * δ ^ i.1)
    have hsum_eq :
        (∑ S ∈ (Finset.range k_tot).powerset,
          ((-1 : K) ^ (k_tot - S.card)) • (W + ∑ i ∈ S, A ^ (b i * δ ^ i)) ^ k_tot) =
        ∑ S : Finset (Fin k_tot),
          (-1 : Matrix (Fin m) (Fin m) K) ^ (k_tot - S.card) *
            (W + ∑ i ∈ S, A ^ (b i.1 * δ ^ i.1)) ^ k_tot := by
      refine Finset.sum_bij (fun S hS => Finset.univ.filter fun j : Fin k_tot => j.1 ∈ S)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro S₁ hS₁ S₂ hS₂ heq
        ext x
        by_cases hx : x < k_tot
        · have hx' := congrArg (fun T : Finset (Fin k_tot) => (⟨x, hx⟩ : Fin k_tot) ∈ T) heq
          simpa using hx'
        · have h1' : x ∉ S₁ := fun h => hx (Finset.mem_range.mp (Finset.mem_powerset.mp hS₁ h))
          have h2' : x ∉ S₂ := fun h => hx (Finset.mem_range.mp (Finset.mem_powerset.mp hS₂ h))
          simp [h1', h2']
      · intro T _
        refine ⟨T.image Fin.val, Finset.mem_powerset.mpr (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact Finset.mem_range.mpr j.2), ?_⟩
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨a, ha, heq⟩ => Fin.ext heq ▸ ha, fun hj => ⟨j, hj, rfl⟩⟩
      · intro S hS
        have hcard : (Finset.univ.filter fun j : Fin k_tot => j.1 ∈ S).card = S.card := by
          refine Finset.card_bij (fun j _ => j.1)
            (fun j hj => (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun x hx => ⟨⟨x, Finset.mem_range.mp (Finset.mem_powerset.mp hS hx)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
        have hsum_in : ∑ i ∈ S, A ^ (b i * δ ^ i) =
            ∑ i ∈ Finset.univ.filter (fun j : Fin k_tot => j.1 ∈ S), A ^ (b i.1 * δ ^ i.1) := by
          symm
          refine Finset.sum_bij (fun j _ => j.1)
            (fun j hj => (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun x hx => ⟨⟨x, Finset.mem_range.mp (Finset.mem_powerset.mp hS hx)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hcard, hsum_in]
        have hneg : (-1 : Matrix (Fin m) (Fin m) K) ^ (k_tot - S.card) =
            algebraMap K (Matrix (Fin m) (Fin m) K) ((-1 : K) ^ (k_tot - S.card)) := by
          rw [map_pow, map_neg, map_one]
        rw [hneg, Algebra.smul_def]
    have hbase_sum : ∑ i : Fin k_tot, b i.1 * δ ^ i.1 = N := by
      rw [Fin.sum_univ_eq_sum_range (fun i => b i * δ ^ i) k_tot]
      have hlt : N < δ ^ k_tot := Nat.lt_pow_succ_log_self (by omega : 1 < δ) N
      have hrec : ∀ (k n : ℕ), n < δ ^ k → ∑ i ∈ Finset.range k, (n / δ ^ i % δ) * δ ^ i = n := by
        intro k
        induction k with
        | zero => intro n hn; simp at hn; simp [hn]
        | succ k ih =>
          intro n hn
          rw [Finset.sum_range_succ']
          have hdiv_lt : n / δ < δ ^ k := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]; rwa [← pow_succ]
          have hshift : ∀ i, n / δ ^ (i + 1) = (n / δ) / δ ^ i := fun i => by
            rw [pow_succ', Nat.div_div_eq_div_mul]
          have hmul : ∑ i ∈ Finset.range k, (n / δ ^ (i + 1) % δ) * δ ^ (i + 1) =
              δ * ∑ i ∈ Finset.range k, ((n / δ) / δ ^ i % δ) * δ ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hshift i, pow_succ']; ring
          rw [hmul, ih (n / δ) hdiv_lt]
          simp only [pow_zero, Nat.div_one, mul_one]
          exact Nat.div_add_mod n δ
      exact hrec k_tot N hlt
    rw [hsum_eq, hcm, hbase_sum]
    have hfac_cast : ((k_tot.factorial : Matrix (Fin m) (Fin m) K) * A ^ N) uv.1 uv.2 =
        (k_tot.factorial : K) * (A ^ N) uv.1 uv.2 := by
      rw [← map_natCast (algebraMap K (Matrix (Fin m) (Fin m) K)), ← Algebra.smul_def,
        Matrix.smul_apply, smul_eq_mul]
    rw [hfac_cast, ← mul_assoc]
    have hfac_ne : (k_tot.factorial : K) ≠ 0 := by
      rcases hchar_k with h0 | hgt
      · intro hz
        have hdvd := (ringChar.spec K k_tot.factorial).mp hz
        rw [h0, zero_dvd_iff] at hdvd
        exact Nat.factorial_ne_zero k_tot hdvd
      · intro hz
        have hdvd : ringChar K ∣ k_tot.factorial := (ringChar.spec K k_tot.factorial).mp hz
        have hp : Nat.Prime (ringChar K) := by
          rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
          · exact hp
          · omega
        have hle := (Nat.Prime.dvd_factorial hp).mp hdvd
        omega
    rw [inv_mul_cancel₀ hfac_ne, one_mul]
  have hres : ∃ (outBlock : Fin m × Fin m ↪ Fin (s₀ + m ^ 2))
      (P : MatrixRegProg K m (s₀ + m ^ 2)),
      P.IsPassive outBlock ∧
      (P.inputCount : ℝ) ≤ 4 * (δ : ℝ) * (N : ℝ) ^ (Real.log 4 / Real.log (δ : ℝ)) ∧
      P.CleanlyComputes outBlock (fun A => A ^ N) :=
    ⟨outV, Pfinal, matProdAccumAux_isPassive eL workW outV hdisjWV hdisjLV k_tot C k_tot 1,
      hreal_bound, hPfinal_clean⟩
  exact hs_eq ▸ hres

/-- **Theorem 5.2** (`thm:catalytic-matrix-powering` of `arXiv:2609.18692`):
let `r ≥ 2`, `N ≥ 1`, `δ = 2 * r - 1`, `ℓ = ⌊log_δ N⌋`, and let `p` be a prime with
`p > max δ (ℓ + 1)`. For every `m : ℕ`, there exists a passive register program over `ZMod p`
on `2 * m ^ 2 + (m ^ 2 + r - 1).choose (r - 1) - 1` scalar registers cleanly computing
`A ↦ A ^ N` on `M_m(ZMod p)` using at most `4 * δ * N ^ (log 4 / log δ)` input accesses to `A`. -/
theorem catalytic_matrix_powering {r N m p : ℕ} [Fact p.Prime]
    (hr : 2 ≤ r) (hN : 1 ≤ N)
    (hp : max (2 * r - 1) (Nat.log (2 * r - 1) N + 1) < p) :
    let δ := 2 * r - 1
    let s := 2 * m ^ 2 + (m ^ 2 + r - 1).choose (r - 1) - 1
    ∃ (outBlock : Fin m × Fin m ↪ Fin s) (P : MatrixRegProg (ZMod p) m s),
      P.IsPassive outBlock ∧
      (P.inputCount : ℝ) ≤ 4 * (δ : ℝ) * (N : ℝ) ^ (Real.log 4 / Real.log (δ : ℝ)) ∧
      P.CleanlyComputes outBlock (fun A => A ^ N) := by
  have hchar : ringChar (ZMod p) = 0 ∨
      max (2 * r - 1) (Nat.log (2 * r - 1) N + 1) < ringChar (ZMod p) :=
    Or.inr (by rwa [ZMod.ringChar_zmod_n p])
  exact catalytic_matrix_powering_field (K := ZMod p) (m := m) hr hN hchar

end Papers.arxiv_2609_18692

