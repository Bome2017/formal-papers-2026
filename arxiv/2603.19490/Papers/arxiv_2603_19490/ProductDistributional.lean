module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Aleksa Milojević, Benny
   Sudakov, Istvan Tomon, "Communication Complexity of Disjointness under Product
   Distributions", arXiv:2603.19490 (v1), https://arxiv.org/abs/2603.19490v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.Distributional
public import PaperLib.Computability.CommunicationComplexity.ProtocolTree
public import Papers.arxiv_2603_19490.Subprotocol

/-!
# Strong Distributional Communication Complexity of Disjointness under Product Distributions

This module formalizes the multi-round Nisan–Wigderson protocol assembly and the
$O(\sqrt{n \log_2(1/\varepsilon)})$ upper bound on the strong distributional communication
complexity of set disjointness under product distributions:

1. **Multi-round recursive protocol assembly**: `buildDisjTree` iterates the single-round
   Nisan–Wigderson subprotocol `exists_nw_subprotocol`, halving the active ground-set size bound
   $k$ at each round until $|X| \le 4 \log_2(1/\varepsilon)$ and then finishing with the exact
   terminal disjointness protocol tree `termDisjTree X`.
2. **Tree depth and distributional error bounds**: `exists_product_disj_commTree` constructs,
   for any $n \in \mathbb{N}$, product distribution $\mu_A \otimes \mu_B$ on
   $2^{[n]} \times 2^{[n]}$, and $\varepsilon \in (0, 1/2)$, a deterministic communication tree $T$
   of depth at most $454 \sqrt{n \log_2(1/\varepsilon)}$ and distributional error at most
   $\varepsilon$ for $\mathsf{DISJ}_n$.
3. **Strong distributional communication complexity bound**: `strongDistCommComplexity_disjFn_le`
   establishes $SD_\varepsilon(\mathsf{DISJ}_n) \le 908 \sqrt{n \log_2(1/\varepsilon)}$ for all
   $n \in \mathbb{N}$ and $\varepsilon \in (0, 1/2)$.

## Main declarations

- `Papers.arxiv_2603_19490.exists_product_disj_commTree`.
- `Papers.arxiv_2603_19490.strongDistCommComplexity_disjFn_le`.

## Source correspondence

- `main.tex` (`arXiv:2603.19490v1`), Section 1
  (`\label{thm:main_product}`, lines 175–178) and Section 3 (`\label{sec:reduction}`,
  lines 219–228):
  - Multi-round iteration of the subprotocol and terminal step on $|X| \le 4\log_2(1/\varepsilon)$
    (lines 224–227): `exists_product_disj_commTree`.
  - Strong distributional complexity bound $SD_\varepsilon(\mathsf{DISJ}_n) \le
    O(\sqrt{n\log_2(1/\varepsilon)})$ (`\label{thm:main_product}`, lines 175–178):
    `strongDistCommComplexity_disjFn_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open CommunicationComplexity (CommTree)

namespace Papers.arxiv_2603_19490

/-! ### Auxiliary logarithmic and error-coefficient bounds -/

private lemma logb_inv_eps_gt_one {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    1 < Real.logb 2 (1 / ε) := by
  have h2 : (2 : ℝ) < 1 / ε := by
    have h := one_div_lt_one_div_of_lt hε₀ hε₁
    linarith [show (1 : ℝ) / (1 / 2) = 2 by norm_num]
  exact (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm.trans_lt
    (Real.logb_lt_logb (by norm_num) (by norm_num) h2)

private def errCoeff (ε : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else ε * (1 - 1 / (m : ℝ))

private lemma errCoeff_nonneg {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) : 0 ≤ errCoeff ε m := by
  dsimp only [errCoeff]
  split_ifs with hm
  · exact le_rfl
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    have hdiv : 1 / (m : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hm1
    exact mul_nonneg hε (by linarith)

private lemma errCoeff_le {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) : errCoeff ε m ≤ ε := by
  dsimp only [errCoeff]
  split_ifs with hm
  · exact hε
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hdiv : 0 ≤ 1 / (m : ℝ) := by positivity
    nlinarith

private lemma errCoeff_mono {ε : ℝ} (hε : 0 ≤ ε) {a b : ℕ} (hab : a ≤ b) :
    errCoeff ε a ≤ errCoeff ε b := by
  by_cases ha : a = 0
  · subst ha
    simpa [errCoeff] using errCoeff_nonneg hε b
  · have hb : b ≠ 0 := by omega
    simp only [errCoeff, ha, hb, ↓reduceIte]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
    have hab_real : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    have hdiv : 1 / (b : ℝ) ≤ 1 / (a : ℝ) :=
      one_div_le_one_div_of_le ha_pos hab_real
    exact mul_le_mul_of_nonneg_left (by linarith) hε

private lemma half_le_errCoeff {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} (hm : 2 ≤ m) :
    ε / 2 ≤ errCoeff ε m := by
  have hm0 : m ≠ 0 := by omega
  simp only [errCoeff, hm0, ↓reduceIte]
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdiv : 1 / (m : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hm2
  nlinarith

private lemma errCoeff_step {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} (hm : 5 ≤ m) :
    errCoeff ε (m / 2) + ε / (2 * (m : ℝ)) ≤ errCoeff ε m := by
  have hm0 : m ≠ 0 := by omega
  have hm20 : m / 2 ≠ 0 := by omega
  simp only [errCoeff, hm0, hm20, ↓reduceIte]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm2_pos : (0 : ℝ) < ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m / 2)
  have hnat : 3 * (m / 2) ≤ 2 * m := by omega
  have hreal : 3 * ((m / 2 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnat
  have hfrac : 3 / (2 * (m : ℝ)) ≤ 1 / ((m / 2 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hm2_pos]
    linarith
  have hsum : 1 / (m : ℝ) + 1 / (2 * (m : ℝ)) = 3 / (2 * (m : ℝ)) := by
    field_simp [hm_pos.ne']
    ring
  have hlin : (1 - 1 / ((m / 2 : ℕ) : ℝ)) + 1 / (2 * (m : ℝ)) ≤ 1 - 1 / (m : ℝ) := by
    linarith
  calc
    ε * (1 - 1 / ((m / 2 : ℕ) : ℝ)) + ε / (2 * (m : ℝ))
      = ε * ((1 - 1 / ((m / 2 : ℕ) : ℝ)) + 1 / (2 * (m : ℝ))) := by ring
    _ ≤ ε * (1 - 1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hlin hε

private lemma rectErr_termDisjTree_eq_zero {n : ℕ} (μA μB : PMF (Finset (Fin n)))
    (𝒰 𝒱 : Finset (Finset (Fin n))) (X : Finset (Fin n))
    (hdisj : ∀ A ∈ 𝒰, ∀ B ∈ 𝒱, Disjoint (A \ X) (B \ X)) :
    rectErr μA μB 𝒰 𝒱 (termDisjTree X) = 0 := by
  rw [rectErr_def]
  refine Finset.sum_eq_zero fun A hA ↦ Finset.sum_eq_zero fun B hB ↦ ?_
  rw [termDisjTree_reachLabel, CommunicationComplexity.disjFn_apply]
  have heq : Disjoint (A ∩ X) (B ∩ X) ↔ Disjoint A B := by
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h x hxA hxB
      by_cases hxX : x ∈ X
      · exact h (Finset.mem_inter.mpr ⟨hxA, hxX⟩) (Finset.mem_inter.mpr ⟨hxB, hxX⟩)
      · exact Finset.disjoint_left.mp (hdisj A hA B hB)
          (Finset.mem_sdiff.mpr ⟨hxA, hxX⟩) (Finset.mem_sdiff.mpr ⟨hxB, hxX⟩)
    · intro h x hxA hxB
      exact h (Finset.mem_inter.mp hxA).1 (Finset.mem_inter.mp hxB).1
  simp [heq]

/-! ### Multi-round Nisan–Wigderson communication tree assembly -/

private noncomputable def buildDisjTree {n : ℕ} (μA μB : PMF (Finset (Fin n)))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (k : ℕ) (𝒰 𝒱 : Finset (Finset (Fin n))) (X : Finset (Fin n))
    (hk : X.card ≤ k)
    (hdisj : ∀ A ∈ 𝒰, ∀ B ∈ 𝒱, Disjoint (A \ X) (B \ X)) :
    CommTree (Finset (Fin n)) (Finset (Fin n)) Bool :=
  if hX : (X.card : ℝ) ≤ 4 * Real.logb 2 (1 / ε) then
    termDisjTree X
  else if hμ : 0 < ∑ A ∈ 𝒰, (μA A).toReal ∧ 0 < ∑ B ∈ 𝒱, (μB B).toReal then
    let hT := exists_nw_subprotocol μA μB 𝒰 𝒱 X hε₀ hε₁ (not_le.mp hX) hμ.1 hμ.2 hdisj
    hT.choose.bind (Sum.elim CommTree.leaf fun s ↦
      if hs : ∀ A' ∈ s.famA, ∀ B' ∈ s.famB, Disjoint (A' \ s.ground) (B' \ s.ground) then
        buildDisjTree μA μB hε₀ hε₁ (k / 2) s.famA s.famB s.ground
          (by have := s.two_mul_card_le; omega) hs
      else
        CommTree.leaf true)
  else
    CommTree.leaf true
termination_by k
decreasing_by
  have hL := logb_inv_eps_gt_one hε₀ hε₁
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := by linarith [not_le.mp hX]
  have hk_pos : 0 < k := by
    have hX_nat : 0 < X.card := Nat.cast_pos.mp hX_pos
    omega
  exact Nat.div_lt_self hk_pos (by omega)

private lemma buildDisjTree_depth_le {n : ℕ} (μA μB : PMF (Finset (Fin n)))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∀ (k : ℕ) (𝒰 𝒱 : Finset (Finset (Fin n))) (X : Finset (Fin n))
      (hk : X.card ≤ k) (hdisj : ∀ A ∈ 𝒰, ∀ B ∈ 𝒱, Disjoint (A \ X) (B \ X)),
      ((buildDisjTree μA μB hε₀ hε₁ k 𝒰 𝒱 X hk hdisj).depth : ℝ) ≤
        4 * Real.logb 2 (1 / ε) + 1 + 450 * Real.sqrt ((k : ℝ) * Real.logb 2 (1 / ε)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro 𝒰 𝒱 X hk hdisj
    have hL := logb_inv_eps_gt_one hε₀ hε₁
    set L := Real.logb 2 (1 / ε)
    rw [buildDisjTree]
    split_ifs with hX hμ
    · have hterm : ((termDisjTree X).depth : ℝ) ≤ (X.card : ℝ) + 1 := by
        exact_mod_cast termDisjTree_depth_le X
      have hsqrt_nn : 0 ≤ 450 * Real.sqrt ((k : ℝ) * L) := by positivity
      linarith
    · have hX_pos : (0 : ℝ) < (X.card : ℝ) := by linarith [not_le.mp hX]
      have hk_pos : 0 < k := by
        have hX_nat : 0 < X.card := Nat.cast_pos.mp hX_pos
        omega
      have hk_lt : k / 2 < k := Nat.div_lt_self hk_pos (by omega)
      set hT := exists_nw_subprotocol μA μB 𝒰 𝒱 X hε₀ hε₁ (not_le.mp hX) hμ.1 hμ.2 hdisj
      set cont : Bool ⊕ SubState X → CommTree (Finset (Fin n)) (Finset (Fin n)) Bool :=
        Sum.elim CommTree.leaf fun s ↦
          if hs : ∀ A' ∈ s.famA, ∀ B' ∈ s.famB, Disjoint (A' \ s.ground) (B' \ s.ground) then
            buildDisjTree μA μB hε₀ hε₁ (k / 2) s.famA s.famB s.ground
              (by have := s.two_mul_card_le; omega) hs
          else
            CommTree.leaf true
      set R : ℝ := 4 * L + 1 + 450 * Real.sqrt (((k / 2 : ℕ) : ℝ) * L)
      have hR_nn : 0 ≤ R := by positivity
      have hcont_le : ∀ z : Bool ⊕ SubState X, (cont z).depth ≤ Nat.floor R := by
        intro z
        rw [Nat.le_floor_iff hR_nn]
        cases z with
        | inl b =>
          simp only [cont, Sum.elim_inl, CommTree.depth_leaf, Nat.cast_zero]
          exact hR_nn
        | inr s =>
          simp only [cont, Sum.elim_inr]
          split_ifs with hs
          · exact ih (k / 2) hk_lt s.famA s.famB s.ground
              (by have := s.two_mul_card_le; omega) hs
          · simp only [CommTree.depth_leaf, Nat.cast_zero]
            exact hR_nn
      have hbind_nat : (hT.choose.bind cont).depth ≤ hT.choose.depth + Nat.floor R :=
        CommTree.depth_bind_le hT.choose cont hcont_le
      have hbind_real : ((hT.choose.bind cont).depth : ℝ) ≤ (hT.choose.depth : ℝ) + R := by
        have hcast : ((hT.choose.bind cont).depth : ℝ) ≤
            (hT.choose.depth : ℝ) + (Nat.floor R : ℝ) := by
          exact_mod_cast hbind_nat
        linarith [Nat.floor_le hR_nn]
      have hT_depth : (hT.choose.depth : ℝ) ≤ 130 * Real.sqrt ((k : ℝ) * L) := by
        refine hT.choose_spec.1.trans ?_
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
      have h450 : (450 : ℝ) ≤ 320 * Real.sqrt 2 := by
        have h1 : (450 : ℝ) = Real.sqrt (450 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        have h2 : 320 * Real.sqrt 2 = Real.sqrt (320 ^ 2 * 2) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        rw [h1, h2]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hsqrt_mul :
          Real.sqrt (((k / 2 : ℕ) : ℝ) * L) * Real.sqrt 2 ≤ Real.sqrt ((k : ℝ) * L) := by
        rw [← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        have hk2_nat : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
        have hk2_real : 2 * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2_nat
        nlinarith
      have h320 : 450 * Real.sqrt (((k / 2 : ℕ) : ℝ) * L) ≤ 320 * Real.sqrt ((k : ℝ) * L) := by
        have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hmul : (450 * Real.sqrt (((k / 2 : ℕ) : ℝ) * L)) * Real.sqrt 2 ≤
            (320 * Real.sqrt ((k : ℝ) * L)) * Real.sqrt 2 := by
          calc
            (450 * Real.sqrt (((k / 2 : ℕ) : ℝ) * L)) * Real.sqrt 2
              = 450 * (Real.sqrt (((k / 2 : ℕ) : ℝ) * L) * Real.sqrt 2) := by ring
            _ ≤ 450 * Real.sqrt ((k : ℝ) * L) :=
                mul_le_mul_of_nonneg_left hsqrt_mul (by norm_num)
            _ ≤ (320 * Real.sqrt 2) * Real.sqrt ((k : ℝ) * L) :=
                mul_le_mul_of_nonneg_right h450 (Real.sqrt_nonneg _)
            _ = (320 * Real.sqrt ((k : ℝ) * L)) * Real.sqrt 2 := by ring
        exact le_of_mul_le_mul_right hmul hpos
      dsimp only [R] at hbind_real
      linarith
    · simp only [CommTree.depth_leaf, Nat.cast_zero]
      positivity

private lemma buildDisjTree_rectErr_le {n : ℕ} (μA μB : PMF (Finset (Fin n)))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∀ (k : ℕ) (𝒰 𝒱 : Finset (Finset (Fin n))) (X : Finset (Fin n))
      (hk : X.card ≤ k) (hdisj : ∀ A ∈ 𝒰, ∀ B ∈ 𝒱, Disjoint (A \ X) (B \ X)),
      rectErr μA μB 𝒰 𝒱 (buildDisjTree μA μB hε₀ hε₁ k 𝒰 𝒱 X hk hdisj) ≤
        errCoeff ε X.card * rectMeas μA μB 𝒰 𝒱 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro 𝒰 𝒱 X hk hdisj
    have hL := logb_inv_eps_gt_one hε₀ hε₁
    rw [buildDisjTree]
    split_ifs with hX hμ
    · rw [rectErr_termDisjTree_eq_zero μA μB 𝒰 𝒱 X hdisj]
      exact mul_nonneg (errCoeff_nonneg hε₀.le X.card) (rectMeas_nonneg μA μB 𝒰 𝒱)
    · have hX_gt : 4 * Real.logb 2 (1 / ε) < (X.card : ℝ) := not_le.mp hX
      have hm5 : 5 ≤ X.card := by
        have hm4 : 4 < X.card := Nat.cast_lt.mp (by linarith : (4 : ℝ) < (X.card : ℝ))
        omega
      have hk_lt : k / 2 < k := Nat.div_lt_self (by omega) (by omega)
      set hT := exists_nw_subprotocol μA μB 𝒰 𝒱 X hε₀ hε₁ hX_gt hμ.1 hμ.2 hdisj
      set K : SubState X → CommTree (Finset (Fin n)) (Finset (Fin n)) Bool :=
        fun s ↦
          if hs : ∀ A' ∈ s.famA, ∀ B' ∈ s.famB, Disjoint (A' \ s.ground) (B' \ s.ground) then
            buildDisjTree μA μB hε₀ hε₁ (k / 2) s.famA s.famB s.ground
              (by have := s.two_mul_card_le; omega) hs
          else
            CommTree.leaf true
      have hθ : ε / 2 ≤ errCoeff ε (X.card / 2) :=
        half_le_errCoeff hε₀.le (by omega)
      have hK : ∀ s : SubState X, s.famA ⊆ 𝒰 → s.famB ⊆ 𝒱 →
          (∀ A' ∈ s.famA, ∀ B' ∈ s.famB, Disjoint (A' \ s.ground) (B' \ s.ground)) →
          rectErr μA μB s.famA s.famB (K s) ≤
            errCoeff ε (X.card / 2) * rectMeas μA μB s.famA s.famB := by
        intro s _ _ hs
        dsimp only [K]
        split_ifs
        have hs_le : s.ground.card ≤ X.card / 2 := by
          have := s.two_mul_card_le
          omega
        exact (ih (k / 2) hk_lt s.famA s.famB s.ground
          (by have := s.two_mul_card_le; omega) hs).trans
          (mul_le_mul_of_nonneg_right (errCoeff_mono hε₀.le hs_le)
            (rectMeas_nonneg μA μB s.famA s.famB))
      have hsub := hT.choose_spec.2.2 K (errCoeff ε (X.card / 2)) hθ hK
      exact hsub.trans (mul_le_mul_of_nonneg_right (errCoeff_step hε₀.le hm5)
        (rectMeas_nonneg μA μB 𝒰 𝒱))
    · have hA_nn : 0 ≤ ∑ A ∈ 𝒰, (μA A).toReal :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      have hB_nn : 0 ≤ ∑ B ∈ 𝒱, (μB B).toReal :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      have hmeas0 : rectMeas μA μB 𝒰 𝒱 = 0 := by
        rw [rectMeas_def]
        by_cases hA0 : 0 < ∑ A ∈ 𝒰, (μA A).toReal
        · have hB0 : ∑ B ∈ 𝒱, (μB B).toReal = 0 := by
            have hle := not_lt.mp fun hlt ↦ hμ ⟨hA0, hlt⟩
            linarith
          simp [hB0]
        · have hA_eq : ∑ A ∈ 𝒰, (μA A).toReal = 0 := by linarith
          simp [hA_eq]
      calc
        rectErr μA μB 𝒰 𝒱 (CommTree.leaf true)
          ≤ rectMeas μA μB 𝒰 𝒱 := rectErr_le_rectMeas μA μB 𝒰 𝒱 _
        _ = 0 := hmeas0
        _ = errCoeff ε X.card * rectMeas μA μB 𝒰 𝒱 := by rw [hmeas0, mul_zero]

/-! ### Main product-distribution communication tree and strong complexity theorems -/

/-- For every `n : ℕ`, product distribution `μA.prod μB` on `Finset (Fin n) × Finset (Fin n)`, and
error parameter `ε ∈ (0, 1 / 2)`, there exists a deterministic communication tree `T` of depth at
most `454 * √(n * logb 2 (1 / ε))` whose distributional error for set disjointness is at most
`ε`. -/
theorem exists_product_disj_commTree (n : ℕ)
    (μA μB : PMF (Finset (Fin n))) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∃ T : CommTree (Finset (Fin n)) (Finset (Fin n)) Bool,
      (T.depth : ℝ) ≤ 454 * Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε)) ∧
      CommunicationComplexity.distTreeError (μA.prod μB) T
        (CommunicationComplexity.disjFn n) ≤ ε := by
  have hL := logb_inv_eps_gt_one hε₀ hε₁
  set L := Real.logb 2 (1 / ε)
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨CommTree.leaf true, ?_, ?_⟩
    · simp only [CommTree.depth_leaf, Nat.cast_zero]
      positivity
    · rw [← rectErr_univ μA μB, rectErr_def]
      have hzero :
          (∑ A : Finset (Fin 0), ∑ B : Finset (Fin 0),
            if (CommTree.leaf true : CommTree (Finset (Fin 0))
              (Finset (Fin 0)) Bool).reachLabel A B =
                CommunicationComplexity.disjFn 0 (A, B) then 0
            else (μA A).toReal * (μB B).toReal) = 0 := by
        refine Finset.sum_eq_zero fun A _ ↦ Finset.sum_eq_zero fun B _ ↦ ?_
        have hA : A = ∅ := Subsingleton.elim A ∅
        have hB : B = ∅ := Subsingleton.elim B ∅
        subst hA hB
        simp [CommunicationComplexity.disjFn_apply]
      rw [hzero]
      exact hε₀.le
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    by_cases hsmall : (n : ℝ) ≤ 4 * L
    · refine ⟨termDisjTree Finset.univ, ?_, ?_⟩
      · have hdepth_nat : (termDisjTree (Finset.univ : Finset (Fin n))).depth ≤ n + 1 := by
          simpa using termDisjTree_depth_le (Finset.univ : Finset (Fin n))
        have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hdepth_real :
            ((termDisjTree (Finset.univ : Finset (Fin n))).depth : ℝ) ≤ 2 * (n : ℝ) := by
          have hcast : ((termDisjTree (Finset.univ : Finset (Fin n))).depth : ℝ) ≤
              (n : ℝ) + 1 := by
            exact_mod_cast hdepth_nat
          linarith
        have hnsq : (n : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) * L) := by
          calc
            (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg n)).symm
            _ ≤ Real.sqrt (4 * ((n : ℝ) * L)) := by
                apply Real.sqrt_le_sqrt
                have hmul : (n : ℝ) * (n : ℝ) ≤ (n : ℝ) * (4 * L) :=
                  mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg n)
                linarith [show (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) by ring]
            _ = Real.sqrt 4 * Real.sqrt ((n : ℝ) * L) := Real.sqrt_mul (by norm_num) _
            _ = 2 * Real.sqrt ((n : ℝ) * L) := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hsqrt_nn : 0 ≤ Real.sqrt ((n : ℝ) * L) := Real.sqrt_nonneg _
        linarith
      · rw [← rectErr_univ μA μB, rectErr_termDisjTree_eq_zero μA μB Finset.univ Finset.univ
          Finset.univ (fun A _ B _ ↦
            Finset.disjoint_left.mpr fun x hx _ ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_univ x))]
        exact hε₀.le
    · have hlarge : 4 * L < (n : ℝ) := not_le.mp hsmall
      have hdisj_univ :
          ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))),
            ∀ B ∈ (Finset.univ : Finset (Finset (Fin n))),
            Disjoint (A \ Finset.univ) (B \ Finset.univ) :=
        fun A _ B _ ↦
          Finset.disjoint_left.mpr fun x hx _ ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_univ x)
      have hk_univ : (Finset.univ : Finset (Fin n)).card ≤ n := by simp
      refine ⟨buildDisjTree μA μB hε₀ hε₁ n Finset.univ Finset.univ Finset.univ hk_univ
        hdisj_univ, ?_, ?_⟩
      · have hbuild := buildDisjTree_depth_le μA μB hε₀ hε₁ n Finset.univ Finset.univ
          Finset.univ hk_univ hdisj_univ
        have h4L : 4 * L + 1 ≤ 4 * Real.sqrt ((n : ℝ) * L) := by
          have h2L : 2 * L ≤ Real.sqrt ((n : ℝ) * L) := by
            calc
              2 * L = Real.sqrt ((2 * L) ^ 2) := (Real.sqrt_sq (by positivity)).symm
              _ ≤ Real.sqrt ((n : ℝ) * L) := by
                  apply Real.sqrt_le_sqrt
                  nlinarith
          linarith
        linarith
      · rw [← rectErr_univ μA μB]
        have herr := buildDisjTree_rectErr_le μA μB hε₀ hε₁ n Finset.univ Finset.univ
          Finset.univ hk_univ hdisj_univ
        rw [rectMeas_univ, mul_one, Finset.card_univ, Fintype.card_fin] at herr
        exact herr.trans (errCoeff_le hε₀.le n)

/-- Strong (worst-product-distribution) distributional communication complexity of $n$-bit set
disjointness satisfies $SD_\varepsilon(\mathsf{DISJ}_n) \le O(\sqrt{n \log_2(1/\varepsilon)})$
for all $n \in \mathbb{N}$ and $\varepsilon \in (0, 1/2)$ (with explicit constant $908$). -/
theorem strongDistCommComplexity_disjFn_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (CommunicationComplexity.strongDistCommComplexity ε
        (CommunicationComplexity.disjFn n) : ℝ) ≤
        C * Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε)) := by
  refine ⟨908, by norm_num, fun n ε hε₀ hε₁ ↦ ?_⟩
  set B : ℝ := 908 * Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε))
  have hB_nn : 0 ≤ B := by positivity
  have hnat :
      CommunicationComplexity.strongDistCommComplexity ε
        (CommunicationComplexity.disjFn n) ≤ Nat.floor B := by
    refine CommunicationComplexity.strongDistCommComplexity_le_of_forall fun μA μB ↦ ?_
    obtain ⟨T, hdepth, herr⟩ := exists_product_disj_commTree n μA μB hε₀ hε₁
    refine (CommunicationComplexity.distCommComplexity_le_of_commTree hε₀.le T herr).trans ?_
    rw [Nat.le_floor_iff hB_nn]
    push_cast
    dsimp only [B]
    linarith
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hB_nn)

end Papers.arxiv_2603_19490
