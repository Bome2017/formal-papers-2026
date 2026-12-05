module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Aksenov, Eve Bodnia, Michael H.
   Freedman, Michael Mulligan, "Compression is all you need: Modeling Mathematics",
   arXiv:2603.20396 (v1), https://arxiv.org/abs/2603.20396. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20396.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

/-!
# Appendix Expansion Theorems for Double-Logarithmic and Finite Macro Sets

Formalization of Appendix A and Section 3.5.3 of
*Compression is all you need: Modeling Mathematics* (`arXiv:2603.20396v1`):
- Theorem 6: `doubleLogMacroSet`, `doubleLogMacroSet_ncard_inter_abelianBall_le`,
  `doubleLogGreedyLen`, and `abelian_double_log_expansion_one`.
- Theorem 7: `abelian_finite_expansion_one`.
- Remark 6: `abelian_double_log_expansion` and `abelian_finite_expansion` on `A_n` (`1 ≤ n`).
- Section 3.5.3: `abelianWrappedLength_doubleLog_zero`, `abelianWrappedLength_doubleLog_succ`,
  `abelianDepth_doubleLog`, and `abelianDepth_doubleLog_zero`.

In the double-logarithmic regime `M = {b^{b^j} : j ≥ 0}` in `A_1` (`b ≥ 2`), `m_0 = b ∉ G`
requires `b` primitive copies to represent and has `depth(m_0) = 1` rather than `0`, yielding
`depth(m_j) = j + 1` for all `j ≥ 0` (`abelianDepth_doubleLog`, `abelianDepth_doubleLog_zero`).
-/

public section
namespace Papers.arxiv_2603_20396
private theorem abelianExpansion_lift_of_not_subset {n s R : ℕ} {M : Set (Fin n →₀ ℕ)}
    (hR : ¬ abelianBall n R ⊆ abelianAugBall n M s) :
    ∃ fVal : ℕ, abelianExpansion n M s = fVal ∧ fVal < R := by
  have hlt : abelianExpansion n M s < (R : ℕ∞) := abelianExpansion_lt_of_not_subset hR
  have hne : abelianExpansion n M s ≠ ⊤ := ne_of_lt (lt_trans hlt (WithTop.coe_lt_top R))
  lift abelianExpansion n M s to ℕ using hne with fVal hfVal; exact ⟨fVal, rfl, Nat.cast_lt.mp hlt⟩
/-! ### 1. Double-Logarithmic Macro Set and Density Bound -/
section DoubleLogDensity
/-- The double-logarithmic macro set `M = {b^{b^j} a_i : i ∈ Fin n, j ≥ 0}` in `A_n`. -/
@[expose] noncomputable def doubleLogMacroSet (n b : ℕ) : Set (Fin n →₀ ℕ) :=
  {w | ∃ (i : Fin n) (j : ℕ), w = (b ^ (b ^ j)) • abelianGen i}
/-- Definitional unfolding of `doubleLogMacroSet`. -/
theorem doubleLogMacroSet_def (n b : ℕ) :
    doubleLogMacroSet n b = {w | ∃ (i : Fin n) (j : ℕ), w = (b ^ (b ^ j)) • abelianGen i} := rfl
/-- Membership in `doubleLogMacroSet n b`. -/
@[simp, grind =] theorem mem_doubleLogMacroSet_iff {n b : ℕ} {w : Fin n →₀ ℕ} :
    w ∈ doubleLogMacroSet n b ↔ ∃ (i : Fin n) (j : ℕ), w = (b ^ (b ^ j)) • abelianGen i := Iff.rfl

/-- Double-logarithmic density bound on `A_n`: for `2 ≤ b` and `b ≤ r`,
`|(doubleLogMacroSet n b ∩ B_G(r))| ≤ n (log_b log_b r + 1)`. -/
theorem doubleLogMacroSet_ncard_inter_abelianBall_le {n b r : ℕ} (hb : 2 ≤ b) (hr : b ≤ r) :
    ((doubleLogMacroSet n b ∩ abelianBall n r).ncard : ℝ) ≤
      (n : ℝ) * (Real.logb b (Real.logb b r) + 1) := by
  have hb_real : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hlogb1_ge_one : (1 : ℝ) ≤ Real.logb (b : ℝ) (r : ℝ) :=
    (Real.logb_self_eq_one hb_real).symm.trans_le
      (Real.logb_le_logb_of_le hb_real hb_pos (by exact_mod_cast hr))
  let J : ℕ := Nat.floor (Real.logb (b : ℝ) (Real.logb (b : ℝ) (r : ℝ)))
  let enum : Fin n × Fin (J + 1) → (Fin n →₀ ℕ) := fun p ↦ (b ^ (b ^ (p.2 : ℕ))) • abelianGen p.1
  have hsub : doubleLogMacroSet n b ∩ abelianBall n r ⊆ Set.range enum := by
    rintro w ⟨⟨i, j, rfl⟩, hw⟩
    rw [mem_abelianBall_iff, abelianLength_smul, abelianLength_abelianGen, mul_one] at hw
    have hj_le_J : j ≤ J := by
      cases j with | zero => exact Nat.zero_le J | succ k =>
        have hpow_le : ((b : ℝ) ^ (b ^ (k + 1) : ℕ)) ≤ (r : ℝ) := by exact_mod_cast hw
        have hstep1 : ((b ^ (k + 1) : ℕ) : ℝ) ≤ Real.logb (b : ℝ) (r : ℝ) := by
          rw [← Real.rpow_natCast] at hpow_le
          rw [← Real.logb_rpow hb_pos hb_real.ne' (x := ((b ^ (k + 1) : ℕ) : ℝ))]
          exact Real.logb_le_logb_of_le hb_real (by positivity) hpow_le
        have hstep2 : ((k + 1 : ℕ) : ℝ) ≤ Real.logb (b : ℝ) (Real.logb (b : ℝ) (r : ℝ)) := by
          push_cast at hstep1; rw [← Real.rpow_natCast] at hstep1
          rw [← Real.logb_rpow hb_pos hb_real.ne' (x := ((k + 1 : ℕ) : ℝ))]
          exact Real.logb_le_logb_of_le hb_real (by positivity) hstep1
        exact Nat.le_floor hstep2
    exact ⟨(i, ⟨j, Nat.lt_succ_of_le hj_le_J⟩), rfl⟩
  have hcard_nat : (doubleLogMacroSet n b ∩ abelianBall n r).ncard ≤ n * (J + 1) := by
    calc (doubleLogMacroSet n b ∩ abelianBall n r).ncard
        ≤ (Set.range enum).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
      _ = (enum '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Fin n × Fin (J + 1))).ncard := Set.ncard_image_le
      _ = n * (J + 1) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp
  calc ((doubleLogMacroSet n b ∩ abelianBall n r).ncard : ℝ)
      ≤ (n : ℝ) * ((J : ℝ) + 1) := by exact_mod_cast hcard_nat
    _ ≤ (n : ℝ) * (Real.logb (b : ℝ) (Real.logb (b : ℝ) (r : ℝ)) + 1) := by
        have := Nat.floor_le (Real.logb_nonneg hb_real hlogb1_ge_one); gcongr
end DoubleLogDensity

/-! ### 2. Greedy Recurrence and Double-Logarithmic Expansion on `A_1` (Theorem 6) -/
section DoubleLogOne

/-- The greedy representation length recurrence `T_k = |b^{b^k} - 1|_{G'}`:
`T_0 = b - 1` and `T_{k+1} = (b^{b^k(b-1)} - 1) + T_k`. -/
@[expose] def doubleLogGreedyLen (b : ℕ) : ℕ → ℕ
  | 0 => b - 1
  | k + 1 => (b ^ (b ^ k * (b - 1)) - 1) + doubleLogGreedyLen b k

@[simp, grind =] theorem doubleLogGreedyLen_zero (b : ℕ) : doubleLogGreedyLen b 0 = b - 1 := rfl
@[simp, grind =] theorem doubleLogGreedyLen_succ (b k : ℕ) :
    doubleLogGreedyLen b (k + 1) = (b ^ (b ^ k * (b - 1)) - 1) + doubleLogGreedyLen b k := rfl

private def greedyCost (b : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => x / (b ^ (b ^ k)) + greedyCost b k (x % (b ^ (b ^ k)))
private theorem greedyCost_zero (b m : ℕ) : greedyCost b m 0 = 0 := by
  induction m with | zero => rfl | succ m ih => simp [greedyCost, ih]
private theorem tower_split (b k : ℕ) (hb : 1 ≤ b) :
    b ^ (b ^ (k + 1)) = b ^ (b ^ k * (b - 1)) * b ^ (b ^ k) := by
  have hsub : b ^ k * (b - 1) + b ^ k = b ^ (k + 1) := by
    calc b ^ k * (b - 1) + b ^ k = b ^ k * ((b - 1) + 1) := by ring
      _ = b ^ k * b := by rw [Nat.sub_add_cancel hb]
      _ = b ^ (k + 1) := (pow_succ b k).symm
  rw [← hsub, pow_add]
private theorem two_le_tower (b k : ℕ) (hb : 2 ≤ b) : 2 ≤ b ^ (b ^ k) :=
  le_trans hb (Nat.le_self_pow (pow_ne_zero k (by omega)) b)
private theorem greedyCost_sub_one (b k : ℕ) (hb : 2 ≤ b) :
    greedyCost b k (b ^ (b ^ k) - 1) = doubleLogGreedyLen b k := by
  induction k with | zero => simp [greedyCost] | succ k ih =>
    have hm_pos : 0 < b ^ (b ^ k) := by have := two_le_tower b k hb; omega
    have hq_pos := Nat.one_le_pow (b ^ k * (b - 1)) b (by omega)
    have hsplit : b ^ (b ^ (k + 1)) - 1 =
        (b ^ (b ^ k) - 1) + (b ^ (b ^ k * (b - 1)) - 1) * b ^ (b ^ k) := by
      rw [tower_split b k (by omega)]; zify [hq_pos, hm_pos, Nat.mul_pos hq_pos hm_pos]; ring
    have hrem_lt := Nat.sub_lt hm_pos Nat.one_pos
    simp only [greedyCost, doubleLogGreedyLen_succ]
    rw [hsplit, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hrem_lt, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt, ih]
private theorem greedyCost_one (b k : ℕ) (hb : 2 ≤ b) : greedyCost b k 1 = 1 := by
  induction k with | zero => rfl | succ k ih =>
    have hlt : 1 < b ^ (b ^ k) := by have := two_le_tower b k hb; omega
    simp [greedyCost, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, ih]
private theorem greedyCost_tower (b k j : ℕ) (hb : 2 ≤ b) (hj : j < k) :
    greedyCost b k (b ^ (b ^ j)) = 1 := by
  induction k with | zero => omega | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have hpow_lt :=
        Nat.pow_lt_pow_right (by omega : 1 < b) (Nat.pow_lt_pow_right (by omega : 1 < b) hlt)
      simp [greedyCost, Nat.div_eq_of_lt hpow_lt, Nat.mod_eq_of_lt hpow_lt, ih hlt]
    · have hm_pos : 0 < b ^ (b ^ j) := by have := two_le_tower b j hb; omega
      simp [greedyCost, Nat.div_self hm_pos, greedyCost_zero]
private theorem greedyCost_add_tower_ge (b k z : ℕ) (hb : 2 ≤ b) :
    greedyCost b k z + 1 ≤ greedyCost b k (z + b ^ (b ^ k)) := by
  cases k with | zero => simp only [greedyCost, pow_zero, pow_one]; omega | succ k =>
    have hm_pos : 0 < b ^ (b ^ k) := by have := two_le_tower b k hb; omega
    have hq_ge2 : 2 ≤ b ^ (b ^ k * (b - 1)) :=
      le_trans hb (Nat.le_self_pow (mul_ne_zero (pow_ne_zero k (by omega)) (by omega)) b)
    simp only [greedyCost]
    rw [tower_split b k (by omega), Nat.add_mul_div_right _ _ hm_pos, Nat.add_mul_mod_self_right]
    omega

private theorem greedyCost_add_le (b k x y : ℕ) (hb : 2 ≤ b) :
    greedyCost b k (x + y) ≤ greedyCost b k x + greedyCost b k y := by
  induction k generalizing x y with | zero => simp [greedyCost] | succ k ih =>
    set M := b ^ (b ^ k)
    have hM_pos : 0 < M := by have := two_le_tower b k hb; omega
    have hxy0 : x + y = (x / M + y / M) * M + (x % M + y % M) := by
      have hx := Nat.div_add_mod' x M; have hy := Nat.div_add_mod' y M; linarith
    simp only [greedyCost]
    change (x + y) / M + greedyCost b k ((x + y) % M) ≤
      x / M + greedyCost b k (x % M) + (y / M + greedyCost b k (y % M))
    by_cases hrem : x % M + y % M < M
    · have hxy : x + y = (x % M + y % M) + (x / M + y / M) * M := by linarith
      rw [hxy, Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hrem, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]; have := ih (x % M) (y % M); omega
    · have hrem_lt : x % M + y % M - M < M := by
        have := Nat.mod_lt x hM_pos; have := Nat.mod_lt y hM_pos; omega
      have hxy : x + y = (x % M + y % M - M) + (x / M + y / M + 1) * M := by
        have : (x / M + y / M + 1) * M = (x / M + y / M) * M + M := by ring
        omega
      rw [hxy, Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hrem_lt, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      have := ih (x % M) (y % M); have hcarry := greedyCost_add_tower_ge b k (x % M + y % M - M) hb
      rw [Nat.sub_add_cancel (by omega)] at hcarry; omega
private theorem abelianAugLength_one_nsmul_le (b c x : ℕ) :
    abelianAugLength 1 (doubleLogMacroSet 1 b) ((c * x) • abelianGen 0) ≤
      c * abelianAugLength 1 (doubleLogMacroSet 1 b) (x • abelianGen 0) := by
  induction c with | zero => simp | succ c ih =>
    rw [Nat.succ_mul, add_smul, Nat.succ_mul]
    exact (abelianAugLength_add_le 1 _ _ _).trans (Nat.add_le_add_right ih _)
private theorem abelianAugLength_one_tower_le (b k : ℕ) :
    abelianAugLength 1 (doubleLogMacroSet 1 b) ((b ^ (b ^ k)) • abelianGen (0 : Fin 1)) ≤ 1 := by
  simpa using abelianAugLength_le_of_rep (n := 1) (M := doubleLogMacroSet 1 b)
    (w := (b ^ (b ^ k)) • abelianGen 0) (l := [(b ^ (b ^ k)) • abelianGen 0])
    (fun y hy ↦ by rcases List.mem_singleton.mp hy with rfl; exact Or.inr ⟨0, k, rfl⟩) (by simp)
private theorem abelianAugLength_one_div_mod_le (b k x : ℕ) :
    abelianAugLength 1 (doubleLogMacroSet 1 b) (x • abelianGen (0 : Fin 1)) ≤
      x / (b ^ (b ^ k)) +
        abelianAugLength 1 (doubleLogMacroSet 1 b) ((x % (b ^ (b ^ k))) • abelianGen 0) := by
  set M := b ^ (b ^ k); conv_lhs => rw [(Nat.div_add_mod' x M).symm, add_smul]
  calc _ ≤ (x / M) * 1 + abelianAugLength 1 (doubleLogMacroSet 1 b) ((x % M) • abelianGen 0) :=
        (abelianAugLength_add_le 1 _ _ _).trans (Nat.add_le_add_right
          ((abelianAugLength_one_nsmul_le b _ _).trans
            (Nat.mul_le_mul_left _ (abelianAugLength_one_tower_le b k))) _)
    _ = x / M + abelianAugLength 1 (doubleLogMacroSet 1 b) ((x % M) • abelianGen 0) := by ring
private theorem abelianAugLength_doubleLog_lt_le {b k x : ℕ} (hb : 2 ≤ b) (hx : x < b ^ (b ^ k)) :
    abelianAugLength 1 (doubleLogMacroSet 1 b) (x • abelianGen (0 : Fin 1)) ≤
      doubleLogGreedyLen b k := by
  have hgen1 : abelianAugLength 1 (doubleLogMacroSet 1 b) (abelianGen (0 : Fin 1)) ≤ 1 := by
    simpa using abelianAugLength_le_of_rep (n := 1) (M := doubleLogMacroSet 1 b)
      (w := abelianGen 0) (l := [abelianGen 0])
      (fun y hy ↦ by rcases List.mem_singleton.mp hy with rfl; exact Or.inl ⟨0, rfl⟩) (by simp)
  induction k generalizing x with
  | zero =>
    rw [pow_zero, pow_one] at hx
    calc abelianAugLength 1 (doubleLogMacroSet 1 b) (x • abelianGen 0)
        ≤ x * abelianAugLength 1 (doubleLogMacroSet 1 b) (1 • abelianGen 0) := by
          simpa using abelianAugLength_one_nsmul_le b x 1
      _ ≤ x * 1 := Nat.mul_le_mul_left x (by simpa using hgen1)
      _ ≤ doubleLogGreedyLen b 0 := by simp; omega
  | succ k ih =>
    have hM_pos : 0 < b ^ (b ^ k) := by have := two_le_tower b k hb; omega
    have hq_lt : x / (b ^ (b ^ k)) < b ^ (b ^ k * (b - 1)) := by
      rw [tower_split b k (by omega), mul_comm] at hx; exact Nat.div_lt_of_lt_mul hx
    have := (abelianAugLength_one_div_mod_le b k x).trans
      (Nat.add_le_add_left (ih (Nat.mod_lt x hM_pos)) _)
    simp only [doubleLogGreedyLen_succ]; omega
private theorem abelianAugLength_doubleLog_lower_of_lt {b k x : ℕ} (hb : 2 ≤ b)
    (hx : x < b ^ (b ^ k)) :
    greedyCost b k x ≤
      abelianAugLength 1 (doubleLogMacroSet 1 b) (x • abelianGen (0 : Fin 1)) := by
  obtain ⟨l, hl, hsum, hlen⟩ :=
    abelianAugLength_spec 1 (doubleLogMacroSet 1 b) (x • abelianGen (0 : Fin 1))
  have heval : ∀ m : List (Fin 1 →₀ ℕ), m.sum 0 = (m.map fun y ↦ y 0).sum := by
    intro m; induction m with | nil => rfl | cons a t ih => simp [ih]
  have hsum0 : (l.map fun y ↦ y 0).sum = x := by
    have hev : l.sum 0 = (x • abelianGen (0 : Fin 1)) 0 := congrArg (fun w ↦ w 0) hsum
    simp only [abelianGen_apply, ↓reduceIte, Finsupp.smul_apply, smul_eq_mul, mul_one] at hev
    rw [← heval, hev]
  have hterm : ∀ y ∈ l, greedyCost b k (y 0) ≤ 1 := by
    intro y hy
    have hy_le : y 0 ≤ x := by rw [← hsum0]; exact List.le_sum_of_mem (List.mem_map_of_mem hy)
    rcases hl y hy with ⟨i, rfl⟩ | ⟨i, j, rfl⟩
    · fin_cases i; simp [greedyCost_one b k hb]
    · fin_cases i
      change greedyCost b k (((b ^ (b ^ j)) • abelianGen (0 : Fin 1)) 0) ≤ 1
      change ((b ^ (b ^ j)) • abelianGen (0 : Fin 1)) 0 ≤ x at hy_le
      simp only [abelianGen_apply, ↓reduceIte, Finsupp.smul_apply, smul_eq_mul, mul_one] at hy_le ⊢
      have hj_lt : j < k := by
        by_contra hge
        have := Nat.pow_le_pow_right (by omega : 1 ≤ b)
          (Nat.pow_le_pow_right (by omega : 1 ≤ b) (Nat.not_lt.mp hge)); omega
      rw [greedyCost_tower b k j hb hj_lt]
  have hlist_le : ∀ m : List ℕ, greedyCost b k m.sum ≤ (m.map (greedyCost b k)).sum := by
    intro m; induction m with | nil => simp [greedyCost_zero] | cons a t ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (greedyCost_add_le b k a t.sum hb).trans (Nat.add_le_add_left ih _)
  have hmap_le : ((l.map fun y ↦ y 0).map (greedyCost b k)).sum ≤ l.length := by
    clear hl hsum hlen hsum0; induction l with | nil => simp | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := hterm a (List.mem_cons_self ..)
      have := ih (fun y hy ↦ hterm y (List.mem_cons_of_mem _ hy)); linarith
  calc greedyCost b k x = greedyCost b k (l.map fun y ↦ y 0).sum := by rw [hsum0]
    _ ≤ ((l.map fun y ↦ y 0).map (greedyCost b k)).sum := hlist_le _
    _ ≤ l.length := hmap_le
    _ = abelianAugLength 1 (doubleLogMacroSet 1 b) (x • abelianGen 0) := hlen
private theorem abelianAugLength_doubleLog_sub_one {b k : ℕ} (hb : 2 ≤ b) :
    abelianAugLength 1 (doubleLogMacroSet 1 b) ((b ^ (b ^ k) - 1) • abelianGen (0 : Fin 1)) =
      doubleLogGreedyLen b k := by
  have hm_pos : 0 < b ^ (b ^ k) := by have := two_le_tower b k hb; omega
  have hlt : b ^ (b ^ k) - 1 < b ^ (b ^ k) := Nat.sub_lt hm_pos Nat.one_pos
  exact le_antisymm (abelianAugLength_doubleLog_lt_le hb hlt)
    ((greedyCost_sub_one b k hb).symm.trans_le (abelianAugLength_doubleLog_lower_of_lt hb hlt))

private theorem doubleLogGreedyLen_le_tower (b k : ℕ) (hb : 2 ≤ b) :
    doubleLogGreedyLen b k ≤ b ^ (b ^ k) := by
  induction k with | zero => simp | succ k ih =>
    have hq := Nat.pow_le_pow_right (by omega : 1 ≤ b)
      (Nat.le_mul_of_pos_right (b ^ k) (show 0 < b - 1 by omega))
    have hstep : 2 * b ^ (b ^ k * (b - 1)) ≤ b ^ (b ^ (k + 1)) := by
      rw [tower_split b k (by omega), mul_comm (b ^ (b ^ k * (b - 1)))]
      exact Nat.mul_le_mul_right _ (two_le_tower b k hb)
    simp only [doubleLogGreedyLen_succ]; omega

private theorem doubleLogGreedyLen_succ_le_two_mul (b k : ℕ) (hb : 2 ≤ b) :
    doubleLogGreedyLen b (k + 1) ≤ 2 * b ^ (b ^ k * (b - 1)) := by
  have := doubleLogGreedyLen_le_tower b k hb
  have hq := Nat.pow_le_pow_right (by omega : 1 ≤ b)
    (Nat.le_mul_of_pos_right (b ^ k) (show 0 < b - 1 by omega))
  simp only [doubleLogGreedyLen_succ]; omega

private theorem exists_greedy_bracket {b s : ℕ} (hb : 2 ≤ b) (hs : b - 1 ≤ s) :
    ∃ k : ℕ, doubleLogGreedyLen b k ≤ s ∧ s < doubleLogGreedyLen b (k + 1) := by
  have hmono : StrictMono (doubleLogGreedyLen b) := strictMono_nat_of_lt_succ fun k ↦ by
    have hpow := Nat.le_self_pow
      (mul_ne_zero (pow_ne_zero k (show b ≠ 0 by omega)) (show b - 1 ≠ 0 by omega)) b
    simp only [doubleLogGreedyLen_succ]; omega
  have hunb : ∃ m : ℕ, s < doubleLogGreedyLen b m :=
    ⟨s + 1, lt_of_lt_of_le (Nat.lt_succ_self s) (hmono.id_le (s + 1))⟩
  have hm := Nat.find_spec hunb
  cases hfind : Nat.find hunb with
  | zero => rw [hfind, doubleLogGreedyLen_zero] at hm; omega
  | succ k =>
    rw [hfind] at hm; refine ⟨k, ?_, hm⟩; by_contra hnot
    exact Nat.find_min hunb (hfind ▸ Nat.lt_succ_self k) (Nat.not_le.mp hnot)
private theorem tower_rpow_eq {b : ℕ} (hb : 2 ≤ b) (k m : ℕ) (x : ℝ)
    (hx : ((b ^ k * (b - 1) : ℕ) : ℝ) * x = (m : ℝ)) :
    (((b : ℝ) ^ (b ^ k * (b - 1))) ^ x) = ((b ^ m : ℕ) : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le, hx, Real.rpow_natCast]; push_cast; rfl
private theorem scale_rpow_le {c d A s t α y : ℝ} (hA : 0 < A) (hd0 : 0 ≤ d) (hs0 : 0 ≤ s)
    (hα : 0 ≤ α) (hc : c ≤ d / A ^ α) (hst : s ≤ A * t) (hy : d * t ^ α ≤ y) : c * s ^ α ≤ y := by
  have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_right (hs0.trans hst) hA
  have hpow : s ^ α ≤ A ^ α * t ^ α :=
    (Real.rpow_le_rpow hs0 hst hα).trans_eq (Real.mul_rpow hA.le ht0)
  have hAα : 0 < A ^ α := Real.rpow_pos_of_pos hA α
  calc c * s ^ α ≤ (d / A ^ α) * (A ^ α * t ^ α) :=
        mul_le_mul hc hpow (Real.rpow_nonneg hs0 α) (div_nonneg hd0 hAα.le)
    _ = d * t ^ α := by have := hAα.ne'; field_simp
    _ ≤ y := hy
/-- For `A_1` and `b ≥ 2`, `doubleLogMacroSet 1 b` satisfies
`c₁ s^{b/(b-1)} ≤ f_{G'}(s) ≤ c₂ s^{(2b-1)/(b-1)}` for all `s ≥ 1`. -/
theorem abelian_double_log_expansion_one {b : ℕ} (hb : 2 ≤ b) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ s ≥ 1, ∃ fVal : ℕ,
      abelianExpansion 1 (doubleLogMacroSet 1 b) s = fVal ∧
      c₁ * (s : ℝ) ^ ((b : ℝ) / ((b : ℝ) - 1)) ≤ (fVal : ℝ) ∧
      (fVal : ℝ) ≤ c₂ * (s : ℝ) ^ ((2 * (b : ℝ) - 1) / ((b : ℝ) - 1)) := by
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb1_pos : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hb1_cast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one]
  set α : ℝ := (b : ℝ) / ((b : ℝ) - 1); set β : ℝ := (2 * (b : ℝ) - 1) / ((b : ℝ) - 1)
  have hα_pos : 0 < α := div_pos hb_pos hb1_pos
  have hβ_eq : β = 1 + α := by dsimp [α, β]; field_simp; ring
  let c₁ : ℝ := min ((1 / 2 : ℝ) / (2 * (b : ℝ)) ^ α)
    (min ((1 / 2 : ℝ) / (4 : ℝ) ^ α) ((1 / 2 : ℝ) / (2 : ℝ) ^ α))
  let c₂ : ℝ := max (b : ℝ) (3 * (b : ℝ) * (2 : ℝ) ^ α)
  refine ⟨c₁, by dsimp [c₁]; positivity, c₂, lt_of_lt_of_le hb_pos (le_max_left _ _), fun s hs ↦ ?_⟩
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hsβ_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ β := Real.one_le_rpow hs_real (by linarith)
  by_cases hs_small : s < b - 1
  · have hnot : ¬ abelianBall 1 (b - 1) ⊆ abelianAugBall 1 (doubleLogMacroSet 1 b) s := by
      intro hsub
      have hw : (b - 1) • abelianGen (0 : Fin 1) ∈ abelianBall 1 (b - 1) := by
        rw [mem_abelianBall_iff, abelianLength_smul, abelianLength_abelianGen, mul_one]
      have hlen := mem_abelianAugBall_iff_abelianAugLength_le.mp (hsub hw)
      have heq := abelianAugLength_doubleLog_sub_one (b := b) (k := 0) hb
      rw [pow_zero, pow_one, doubleLogGreedyLen_zero] at heq; omega
    obtain ⟨fVal, hfVal, hf_lt⟩ := abelianExpansion_lift_of_not_subset hnot
    have : s ≤ fVal :=
      Nat.cast_le.mp ((natCast_le_abelianExpansion (doubleLogMacroSet 1 b)).trans_eq hfVal)
    have : (1 : ℝ) ≤ (fVal : ℝ) := Nat.one_le_cast.mpr (by omega)
    have : (fVal : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (by omega)
    refine ⟨fVal, hfVal, scale_rpow_le (t := 1) (by linarith) (by norm_num) hs_pos.le
      hα_pos.le (min_le_left _ _) (by exact_mod_cast (show s ≤ 2 * b * 1 by omega))
      (by simp; linarith), by have : (b : ℝ) ≤ c₂ := le_max_left _ _; nlinarith⟩
  · obtain ⟨k, hTk_le, hs_lt_Tk1⟩ := exists_greedy_bracket hb (Nat.not_lt.mp hs_small)
    set m_k := b ^ (b ^ k); have hm_ge2 : 2 ≤ m_k := two_le_tower b k hb
    set w_hi := (m_k - 1) + (s - doubleLogGreedyLen b k + 1) * m_k
    have hw_hi_gt : s < abelianAugLength 1 (doubleLogMacroSet 1 b) (w_hi • abelianGen 0) := by
      have hw_hi_lt_next : w_hi < b ^ (b ^ (k + 1)) := by
        have hq_pos : 1 ≤ b ^ (b ^ k * (b - 1)) := Nat.one_le_pow _ _ (by omega)
        have hcoeff_le : s - doubleLogGreedyLen b k + 2 ≤ b ^ (b ^ k * (b - 1)) := by
          simp only [doubleLogGreedyLen_succ] at hs_lt_Tk1; omega
        have hm1 : (s - doubleLogGreedyLen b k + 1) * m_k + m_k =
            (s - doubleLogGreedyLen b k + 2) * m_k := by ring
        have hm2 := Nat.mul_le_mul_right m_k hcoeff_le
        dsimp [m_k] at hm1 hm2; rw [tower_split b k (by omega)]; dsimp [w_hi, m_k]; omega
      have hcost : greedyCost b (k + 1) w_hi = s + 1 := by
        have hm_pos : 0 < m_k := by omega
        have hrem_lt : m_k - 1 < m_k := Nat.sub_lt hm_pos Nat.one_pos
        dsimp [w_hi, greedyCost]
        rw [Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hrem_lt, Nat.zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt, greedyCost_sub_one b k hb]; omega
      linarith [abelianAugLength_doubleLog_lower_of_lt hb hw_hi_lt_next]
    have hnot_hi : ¬ abelianBall 1 w_hi ⊆ abelianAugBall 1 (doubleLogMacroSet 1 b) s := by
      intro hsub
      have hw : w_hi • abelianGen (0 : Fin 1) ∈ abelianBall 1 w_hi := by
        rw [mem_abelianBall_iff, abelianLength_smul, abelianLength_abelianGen, mul_one]
      exact absurd (mem_abelianAugBall_iff_abelianAugLength_le.mp (hsub hw)) (not_le.mpr hw_hi_gt)
    obtain ⟨fVal, hfVal, hf_lt_hi⟩ := abelianExpansion_lift_of_not_subset hnot_hi
    set w_lo := (s - doubleLogGreedyLen b k + 1) * m_k - 1
    have hsub_lo : abelianBall 1 w_lo ⊆ abelianAugBall 1 (doubleLogMacroSet 1 b) s := by
      intro w hw; rw [mem_abelianBall_iff, abelianLength_def, Fin.sum_univ_one] at hw
      change w 0 ≤ (s - doubleLogGreedyLen b k + 1) * m_k - 1 at hw
      have hw_eq : w = (w 0) • abelianGen (0 : Fin 1) :=
        Finsupp.ext fun j ↦ by fin_cases j; simp [abelianGen_apply]
      rw [mem_abelianAugBall_iff_abelianAugLength_le, hw_eq]
      have hm_pos : 0 < m_k := by omega
      have hq_le : (w 0) / m_k ≤ s - doubleLogGreedyLen b k := by
        have hpos : 1 ≤ (s - doubleLogGreedyLen b k + 1) * m_k := Nat.mul_pos (by omega) (by omega)
        have hlt_mul : w 0 < (s - doubleLogGreedyLen b k + 1) * m_k := by omega
        have := Nat.div_lt_of_lt_mul (by rwa [mul_comm]); omega
      have := (abelianAugLength_one_div_mod_le b k (w 0)).trans
        (Nat.add_le_add_left (abelianAugLength_doubleLog_lt_le hb (Nat.mod_lt _ hm_pos)) _)
      dsimp [m_k] at hq_le; omega
    have hw_lo_le : w_lo ≤ fVal :=
      Nat.cast_le.mp ((natCast_le_abelianExpansion_of_subset hsub_lo).trans_eq hfVal)
    have htower_α : ∀ j : ℕ, (((b : ℝ) ^ (b ^ j * (b - 1))) ^ α) = ((b ^ (b ^ (j + 1)) : ℕ) : ℝ) :=
      fun j ↦ tower_rpow_eq hb j (b ^ (j + 1)) α
        (by push_cast; rw [hb1_cast]; dsimp [α]; field_simp; ring)
    refine ⟨fVal, hfVal, ?_, ?_⟩
    · have hlo_half :
          (1 / 2 : ℝ) * (((s - doubleLogGreedyLen b k + 1 : ℕ) : ℝ) * (m_k : ℝ)) ≤ (fVal : ℝ) := by
        have hpos : 1 ≤ (s - doubleLogGreedyLen b k + 1) * m_k := Nat.mul_pos (by omega) (by omega)
        have hw_lo_real : (w_lo : ℝ) ≤ (fVal : ℝ) := Nat.cast_le.mpr hw_lo_le
        dsimp [w_lo] at hw_lo_real; rw [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_one] at hw_lo_real
        have : (2 : ℝ) ≤ ((s - doubleLogGreedyLen b k + 1 : ℕ) : ℝ) * (m_k : ℝ) := by
          exact_mod_cast (show 2 ≤ (s - doubleLogGreedyLen b k + 1) * m_k by nlinarith)
        linarith
      by_cases hs_le_2T : s ≤ 2 * doubleLogGreedyLen b k
      · have : (1 : ℝ) ≤ ((s - doubleLogGreedyLen b k + 1 : ℕ) : ℝ) :=
          Nat.one_le_cast.mpr (by omega)
        have hhalf_m : (1 / 2 : ℝ) * (m_k : ℝ) ≤ (fVal : ℝ) := by
          nlinarith [show (0 : ℝ) < (m_k : ℝ) by positivity]
        cases k with
        | zero =>
          rw [doubleLogGreedyLen_zero] at hs_le_2T; have hm0 : (m_k : ℝ) = (b : ℝ) := by simp [m_k]
          exact scale_rpow_le (t := 1) (by linarith) (by norm_num) hs_pos.le hα_pos.le
            (min_le_left _ _) (by exact_mod_cast (show s ≤ 2 * b * 1 by omega)) (by simp; linarith)
        | succ k' =>
          have := doubleLogGreedyLen_succ_le_two_mul b k' hb
          have hs_le_4q : (s : ℝ) ≤ 4 * ((b : ℝ) ^ (b ^ k' * (b - 1))) := by
            have : (s : ℝ) ≤ 2 * (2 * (b ^ (b ^ k' * (b - 1)) : ℕ) : ℝ) := by
              exact_mod_cast (show s ≤ 2 * (2 * b ^ (b ^ k' * (b - 1))) by omega)
            push_cast at this; linarith
          exact scale_rpow_le (by norm_num) (by norm_num) hs_pos.le hα_pos.le
            (le_trans (min_le_right _ _) (min_le_left _ _)) hs_le_4q
            (by rw [htower_α k']; exact hhalf_m)
      · have hcoeff_ge : (s : ℝ) / 2 ≤ ((s - doubleLogGreedyLen b k + 1 : ℕ) : ℝ) := by
          have : (s : ℝ) ≤ 2 * ((s - doubleLogGreedyLen b k + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show s ≤ 2 * (s - doubleLogGreedyLen b k + 1) by omega)
          linarith
        have := doubleLogGreedyLen_succ_le_two_mul b k hb
        have hs_half_le : (s : ℝ) / 2 ≤ (b : ℝ) ^ (b ^ k * (b - 1)) := by
          have : (s : ℝ) ≤ 2 * ((b ^ (b ^ k * (b - 1)) : ℕ) : ℝ) := by
            exact_mod_cast (show s ≤ 2 * b ^ (b ^ k * (b - 1)) by omega)
          push_cast at this; linarith
        have hm_eq := tower_rpow_eq hb k (b ^ k) (1 / ((b : ℝ) - 1))
          (by push_cast; rw [hb1_cast]; field_simp [hb1_pos.ne'])
        have hm_ge_rpow : ((s : ℝ) / 2) ^ (1 / ((b : ℝ) - 1)) ≤ (m_k : ℝ) :=
          (Real.rpow_le_rpow (by linarith) hs_half_le (div_pos zero_lt_one hb1_pos).le).trans_eq
            (by simpa [m_k] using hm_eq)
        have hprod_rpow :
            ((s : ℝ) / 2) * ((s : ℝ) / 2) ^ (1 / ((b : ℝ) - 1)) =
              (1 / 2 : ℝ) ^ α * (s : ℝ) ^ α := by
          have hα_split : 1 + 1 / ((b : ℝ) - 1) = α := by dsimp [α]; field_simp; ring
          rw [← Real.rpow_one_add' (by linarith) (by linarith [hα_pos]), hα_split,
            show (s : ℝ) / 2 = (1 / 2 : ℝ) * (s : ℝ) by ring, Real.mul_rpow (by norm_num) hs_pos.le]
        have hhalf_rpow : (1 / 2 : ℝ) / (2 : ℝ) ^ α = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ α := by
          rw [Real.div_rpow zero_le_one (by norm_num), Real.one_rpow]; ring
        calc c₁ * (s : ℝ) ^ α ≤ ((1 / 2 : ℝ) / (2 : ℝ) ^ α) * (s : ℝ) ^ α :=
              mul_le_mul_of_nonneg_right
                (le_trans (min_le_right _ _) (min_le_right _ _)) (by positivity)
          _ = (1 / 2 : ℝ) * (((s : ℝ) / 2) * ((s : ℝ) / 2) ^ (1 / ((b : ℝ) - 1))) := by
              rw [hhalf_rpow, hprod_rpow]; ring
          _ ≤ (1 / 2 : ℝ) * (((s - doubleLogGreedyLen b k + 1 : ℕ) : ℝ) * (m_k : ℝ)) := by gcongr
          _ ≤ (fVal : ℝ) := hlo_half
    · have hf_le_3sm : (fVal : ℝ) ≤ 3 * (s : ℝ) * (m_k : ℝ) := by
        have := Nat.mul_le_mul_right m_k (show s - doubleLogGreedyLen b k + 1 ≤ s + 1 by omega)
        have : (s + 1) * m_k + m_k ≤ 3 * s * m_k := by nlinarith
        dsimp [w_hi] at hf_lt_hi; exact_mod_cast (show fVal ≤ 3 * s * m_k by omega)
      have hm_le_bound : (m_k : ℝ) ≤ (b : ℝ) * (2 : ℝ) ^ α * (s : ℝ) ^ α := by
        cases k with
        | zero =>
          have hm0 : (m_k : ℝ) = (b : ℝ) := by simp [m_k]
          have : (1 : ℝ) ≤ (2 : ℝ) ^ α * (s : ℝ) ^ α := one_le_mul_of_one_le_of_one_le
            (Real.one_le_rpow (by norm_num) hα_pos.le) (Real.one_le_rpow hs_real hα_pos.le)
          rw [hm0]; nlinarith
        | succ k' =>
          have hpow_le_2s : ((b : ℝ) ^ (b ^ k' * (b - 1))) ≤ 2 * (s : ℝ) := by
            have : b ^ (b ^ k' * (b - 1)) ≤ doubleLogGreedyLen b (k' + 1) + 1 := by
              simp only [doubleLogGreedyLen_succ]
              have := Nat.one_le_pow (b ^ k' * (b - 1)) b (by omega); omega
            exact_mod_cast (show b ^ (b ^ k' * (b - 1)) ≤ 2 * s by omega)
          have : (m_k : ℝ) ≤ (2 : ℝ) ^ α * (s : ℝ) ^ α :=
            (by rw [htower_α k'] : (m_k : ℝ) = ((b : ℝ) ^ (b ^ k' * (b - 1))) ^ α).trans_le
              ((Real.rpow_le_rpow (by positivity) hpow_le_2s hα_pos.le).trans_eq
                (Real.mul_rpow (by norm_num) hs_pos.le))
          nlinarith [show (1 : ℝ) ≤ (b : ℝ) by linarith,
            Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α, Real.rpow_pos_of_pos hs_pos α]
      have hsβ_eq : (s : ℝ) * (s : ℝ) ^ α = (s : ℝ) ^ β := by
        rw [hβ_eq, Real.rpow_add hs_pos, Real.rpow_one]
      calc (fVal : ℝ) ≤ 3 * (s : ℝ) * (m_k : ℝ) := hf_le_3sm
        _ ≤ 3 * (s : ℝ) * ((b : ℝ) * (2 : ℝ) ^ α * (s : ℝ) ^ α) := by gcongr
        _ = (3 * (b : ℝ) * (2 : ℝ) ^ α) * (s : ℝ) ^ β := by rw [← hsβ_eq]; ring
        _ ≤ c₂ * (s : ℝ) ^ β := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
end DoubleLogOne

/-! ### 3. Remark 6 Extension of Double-Logarithmic Expansion to `A_n` (`1 ≤ n`) -/
section DoubleLogGeneral
private noncomputable def coordEmbed {n : ℕ} (i : Fin n) (u : Fin 1 →₀ ℕ) : Fin n →₀ ℕ :=
  (u 0) • abelianGen i
private theorem coordEmbed_list_sum {n : ℕ} (i : Fin n) (l : List (Fin 1 →₀ ℕ)) :
    coordEmbed i l.sum = (l.map (coordEmbed i)).sum := by
  induction l with | nil => simp [coordEmbed] | cons a t ih => simp [coordEmbed, add_smul, ← ih]
private noncomputable def coordProj {n : ℕ} (i₀ : Fin n) (w : Fin n →₀ ℕ) : Fin 1 →₀ ℕ :=
  (w i₀) • abelianGen 0
private theorem coordProj_list_sum {n : ℕ} (i₀ : Fin n) (l : List (Fin n →₀ ℕ)) :
    coordProj i₀ l.sum = (l.map (coordProj i₀)).sum := by
  induction l with | nil => simp [coordProj] | cons a t ih => simp [coordProj, add_smul, ← ih]
private theorem abelianExpansion_doubleLog_le_one {n b s : ℕ} (hn : 1 ≤ n) :
    abelianExpansion n (doubleLogMacroSet n b) s ≤
      abelianExpansion 1 (doubleLogMacroSet 1 b) s := by
  let i₀ : Fin n := ⟨0, by omega⟩
  refine iSup₂_le fun r hr ↦ natCast_le_abelianExpansion_of_subset fun u hu ↦ ?_
  rw [mem_abelianBall_iff, abelianLength_def, Fin.sum_univ_one] at hu
  have hw_ball : coordEmbed i₀ u ∈ abelianBall n r := by
    rw [mem_abelianBall_iff, coordEmbed, abelianLength_smul, abelianLength_abelianGen, mul_one]
    exact hu
  obtain ⟨l, hl, hsum, hlen⟩ := mem_abelianAugBall_iff.mp (hr hw_ball)
  classical
  refine mem_abelianAugBall_iff.mpr ⟨(l.filter fun y ↦ y i₀ ≠ 0).map (coordProj i₀), ?_, ?_, ?_⟩
  · intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hyl, hyne⟩ := List.mem_filter.mp hy
    rcases hl y hyl with ⟨i, rfl⟩ | ⟨i, j, rfl⟩
    · have hi : i = i₀ := by by_contra hne; simp [abelianGen_apply, hne] at hyne
      subst hi; exact Or.inl ⟨0, by simp [coordProj, abelianGen_apply]⟩
    · have hi : i = i₀ := by by_contra hne; simp [abelianGen_apply, hne] at hyne
      subst hi; exact Or.inr ⟨0, j, by simp [coordProj, abelianGen_apply]⟩
  · have hproj_eq : coordProj i₀ (coordEmbed i₀ u) = u :=
      Finsupp.ext fun j ↦ by fin_cases j; simp [coordProj, coordEmbed, abelianGen_apply]
    have hfilt_sum :
        ((l.filter fun y ↦ y i₀ ≠ 0).map (coordProj i₀)).sum = (l.map (coordProj i₀)).sum := by
      clear hl hsum hlen; induction l with | nil => simp | cons a t ih =>
        by_cases ha : a i₀ = 0
        · rw [List.filter_cons_of_neg (by simp [ha]), List.map_cons, List.sum_cons,
            coordProj, ha, zero_smul, zero_add, ih]
        · rw [List.filter_cons_of_pos (by simp [ha]), List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons, ih]
    rw [hfilt_sum, ← coordProj_list_sum, hsum, hproj_eq]
  · exact (List.length_map ..).trans_le ((List.length_filter_le ..).trans hlen)

private theorem abelianExpansion_one_le_general {n b t : ℕ} :
    abelianExpansion 1 (doubleLogMacroSet 1 b) t ≤
      abelianExpansion n (doubleLogMacroSet n b) (n * t) := by
  refine iSup₂_le fun r hr ↦ natCast_le_abelianExpansion_of_subset fun w hw ↦ ?_
  rw [mem_abelianBall_iff] at hw
  have hcoord : ∀ i : Fin n, ∃ li : List (Fin n →₀ ℕ),
      (∀ y ∈ li, y ∈ abelianAugSet n (doubleLogMacroSet n b)) ∧
      li.sum = (w i) • abelianGen i ∧ li.length ≤ t := by
    intro i
    have hu_ball : (w i) • abelianGen (0 : Fin 1) ∈ abelianBall 1 r := by
      rw [mem_abelianBall_iff, abelianLength_smul, abelianLength_abelianGen, mul_one]
      exact (coord_le_abelianLength w i).trans hw
    obtain ⟨l, hl, hsum, hlen⟩ := mem_abelianAugBall_iff.mp (hr hu_ball)
    refine ⟨l.map (coordEmbed i), ?_, ?_, by simpa using hlen⟩
    · intro y hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      rcases hl z hz with ⟨j, rfl⟩ | ⟨j, m, rfl⟩
      · fin_cases j; exact Or.inl ⟨i, by simp [coordEmbed]⟩
      · fin_cases j; exact Or.inr ⟨i, m, by simp [coordEmbed, abelianGen_apply]⟩
    · rw [← coordEmbed_list_sum, hsum]
      exact Finsupp.ext fun j ↦ by simp [coordEmbed, abelianGen_apply]
  choose fl hfl_mem hfl_sum hfl_len using hcoord
  refine mem_abelianAugBall_iff.mpr ⟨Finset.univ.toList.flatMap fl, ?_, ?_, ?_⟩
  · intro y hy; obtain ⟨i, _, hyi⟩ := List.mem_flatMap.mp hy; exact hfl_mem i y hyi
  · have hflat_sum : ∀ L : List (Fin n), (L.flatMap fl).sum = (L.map fun i ↦ (fl i).sum).sum :=
      fun L ↦ by induction L with | nil => simp | cons a t ih => simp [List.flatMap_cons, ih]
    rw [hflat_sum, List.map_congr_left fun i _ ↦ hfl_sum i, Finset.sum_map_toList,
      ← eq_sum_smul_abelianGen]
  · rw [List.length_flatMap]
    calc (Finset.univ.toList.map (List.length ∘ fl)).sum
        ≤ (Finset.univ.toList.map (List.length ∘ fl)).length • t :=
          List.sum_le_length_nsmul _ t fun m hm ↦ by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm; exact hfl_len i
      _ = n * t := by simp
/-- Extension of double-logarithmic macro polynomial expansion to `A_n` for `1 ≤ n`. -/
theorem abelian_double_log_expansion {n b : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ s ≥ 1, ∃ fVal : ℕ,
      abelianExpansion n (doubleLogMacroSet n b) s = fVal ∧
      c₁ * (s : ℝ) ^ ((b : ℝ) / ((b : ℝ) - 1)) ≤ (fVal : ℝ) ∧
      (fVal : ℝ) ≤ c₂ * (s : ℝ) ^ ((2 * (b : ℝ) - 1) / ((b : ℝ) - 1)) := by
  obtain ⟨d₁, hd₁, d₂, hd₂, h1⟩ := abelian_double_log_expansion_one hb
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  set α : ℝ := (b : ℝ) / ((b : ℝ) - 1)
  have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let c₁ : ℝ := min (1 / (n : ℝ) ^ α) (d₁ / (2 * (n : ℝ)) ^ α)
  refine ⟨c₁, by dsimp [c₁]; positivity, d₂, hd₂, fun s hs ↦ ?_⟩
  obtain ⟨f₁, hf₁_eq, _, hf₁_hi⟩ := h1 s hs
  have hle_top : abelianExpansion n (doubleLogMacroSet n b) s ≤ (f₁ : ℕ∞) :=
    hf₁_eq ▸ abelianExpansion_doubleLog_le_one hn
  have hne_top : abelianExpansion n (doubleLogMacroSet n b) s ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hle_top (WithTop.coe_lt_top f₁))
  lift abelianExpansion n (doubleLogMacroSet n b) s to ℕ using hne_top with fVal hfVal
  refine ⟨fVal, rfl, ?_,
    (by exact_mod_cast (Nat.cast_le.mp hle_top) : (fVal : ℝ) ≤ f₁).trans hf₁_hi⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hs_lt_n : s < n
  · have : s ≤ fVal := Nat.cast_le.mp
      ((natCast_le_abelianExpansion (doubleLogMacroSet n b) (s := s)).trans_eq hfVal.symm)
    have hf_ge1 : (1 : ℝ) ≤ (fVal : ℝ) := by exact_mod_cast (show 1 ≤ fVal by omega)
    exact scale_rpow_le (t := 1) hn_pos zero_le_one hs_pos.le hα_pos.le (min_le_left _ _)
      (by exact_mod_cast (show s ≤ n * 1 by omega)) (by simp; linarith)
  · have hs_ge_n : n ≤ s := Nat.not_lt.mp hs_lt_n; let t := s / n
    obtain ⟨ft, hft_eq, hft_lo, _⟩ := h1 t (Nat.div_pos hs_ge_n (by omega))
    have hmono : (ft : ℕ∞) ≤ (fVal : ℕ∞) := by
      calc (ft : ℕ∞) = abelianExpansion 1 (doubleLogMacroSet 1 b) t := hft_eq.symm
        _ ≤ abelianExpansion n (doubleLogMacroSet n b) (n * t) := abelianExpansion_one_le_general
        _ ≤ abelianExpansion n (doubleLogMacroSet n b) s :=
            iSup₂_le fun r hr ↦ natCast_le_abelianExpansion_of_subset
              (hr.trans (abelianAugBall_mono (Nat.mul_div_le s n)))
        _ = (fVal : ℕ∞) := hfVal.symm
    have hs_le_2nt : (s : ℝ) ≤ 2 * (n : ℝ) * (t : ℝ) := by
      have hdiv := Nat.div_add_mod s n; have hmod := Nat.mod_lt s (show 0 < n by omega)
      have h1 : n ≤ n * t := Nat.le_mul_of_pos_right n (Nat.div_pos hs_ge_n (by omega))
      change n * t + s % n = s at hdiv
      exact (by exact_mod_cast (show s ≤ 2 * (n * t) by omega) :
        (s : ℝ) ≤ 2 * ((n : ℝ) * (t : ℝ))).trans_eq (by ring)
    exact scale_rpow_le (by linarith) hd₁.le hs_pos.le hα_pos.le (min_le_right _ _) hs_le_2nt
      (hft_lo.trans (by exact_mod_cast (Nat.cast_le.mp hmono)))
end DoubleLogGeneral

/-! ### 4. Finite Macro Sets Yield Linear Expansion -/
section FiniteMacro
/-- Linear expansion for finite macro sets on `A_n`: for `1 ≤ n` and any finite `M ⊆ A_n`,
there exists `L ≥ 1` such that `s ≤ f_{G'}(s) ≤ L s` for all `s ≥ 1`. -/
theorem abelian_finite_expansion {n : ℕ} (hn : 1 ≤ n) {M : Set (Fin n →₀ ℕ)} (hM : M.Finite) :
    ∃ L ≥ 1, ∀ s ≥ 1, ∃ fVal : ℕ, abelianExpansion n M s = fVal ∧ s ≤ fVal ∧ fVal ≤ L * s := by
  let L : ℕ := 1 + ∑ m ∈ hM.toFinset, abelianLength m
  refine ⟨L, by omega, fun s hs ↦ ?_⟩
  have hgen_bound : ∀ y ∈ abelianAugSet n M, abelianLength y ≤ L := by
    intro y hy; rcases hy with ⟨i, rfl⟩ | hyM
    · simp [L]
    · have := Finset.single_le_sum (f := abelianLength) (fun _ _ ↦ Nat.zero_le _)
        (hM.mem_toFinset.mpr hyM)
      omega
  have hball_bound : ∀ w ∈ abelianAugBall n M s, abelianLength w ≤ L * s := by
    intro w hw; obtain ⟨l, hl, hsum, hlen⟩ := mem_abelianAugBall_iff.mp hw
    have hmap_sum : (l.map abelianLength).sum ≤ l.length * L := by
      clear hsum hlen; induction l with | nil => simp | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have := hgen_bound a (hl a (List.mem_cons_self ..))
        have := ih (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)); linarith
    rw [← hsum, abelianLength_list_sum]
    exact hmap_sum.trans ((Nat.mul_le_mul_right L hlen).trans_eq (Nat.mul_comm s L))
  have hnot : ¬ abelianBall n (L * s + 1) ⊆ abelianAugBall n M s := by
    intro hsub
    have hw : (L * s + 1) • abelianGen (⟨0, by omega⟩ : Fin n) ∈ abelianBall n (L * s + 1) := by
      rw [mem_abelianBall_iff, abelianLength_smul, abelianLength_abelianGen, mul_one]
    have hlen := hball_bound _ (hsub hw)
    rw [abelianLength_smul, abelianLength_abelianGen, mul_one] at hlen; omega
  obtain ⟨fVal, hfVal, hf_lt⟩ := abelianExpansion_lift_of_not_subset hnot
  exact ⟨fVal, hfVal, Nat.cast_le.mp ((natCast_le_abelianExpansion M).trans_eq hfVal), by omega⟩
/-- Linear expansion for finite macro sets on `A_1`. -/
theorem abelian_finite_expansion_one {M : Set (Fin 1 →₀ ℕ)} (hM : M.Finite) :
    ∃ L ≥ 1, ∀ s ≥ 1, ∃ fVal : ℕ, abelianExpansion 1 M s = fVal ∧ s ≤ fVal ∧ fVal ≤ L * s :=
  abelian_finite_expansion (le_refl 1) hM
end FiniteMacro

/-! ### 5. Section 3.5.3 Wrapped Length and Depth in the Double-Log Regime (`A_1`) -/
section DoubleLogMetrics

private theorem eval_zero_list_sum (l : List (Fin 1 →₀ ℕ)) :
    l.sum 0 = (l.map (· 0)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem fin1_eq_smul_abelianGen (y : Fin 1 →₀ ℕ) :
    y = y 0 • abelianGen 0 := by
  ext
  simp

private theorem sum_le_length_mul {c : ℕ} :
    ∀ {as : List ℕ}, (∀ a ∈ as, a ≤ c) → as.sum ≤ as.length * c
  | [], _ => by simp
  | a :: as, hle => by
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := hle a List.mem_cons_self
    have has := sum_le_length_mul (fun y hy ↦ hle y (List.mem_cons_of_mem a hy))
    omega

private theorem eq_of_le_of_sum_eq_length_mul {c : ℕ} :
    ∀ {as : List ℕ}, (∀ a ∈ as, a ≤ c) → as.sum = as.length * c → ∀ a ∈ as, a = c
  | [], _, _, _, ha => absurd ha List.not_mem_nil
  | a :: as, hle, hsum, x, hx => by
    have ha : a ≤ c := hle a List.mem_cons_self
    have has_le : as.sum ≤ as.length * c :=
      sum_le_length_mul (fun y hy ↦ hle y (List.mem_cons_of_mem a hy))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul] at hsum
    have ha_eq : a = c := by omega
    have has_eq : as.sum = as.length * c := by omega
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ha_eq
    · exact eq_of_le_of_sum_eq_length_mul
        (fun y hy ↦ hle y (List.mem_cons_of_mem a hy)) has_eq x hmem

private theorem foldr_const_zero {α : Type*} (l : List α) {p : α → Prop}
    {inst : ∀ a, Decidable (p a)} (f : α → ℕ) (hfalse : ∀ x ∈ l, ¬ p x) :
    l.foldr (fun v acc ↦ @dite ℕ (p v) (inst v) (fun _ ↦ max (f v) acc) (fun _ ↦ acc)) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hna : ¬ p a := hfalse a List.mem_cons_self
    simp only [List.foldr_cons, hna, ↓reduceDIte]
    exact ih (fun x hx ↦ hfalse x (List.mem_cons_of_mem a hx))

private theorem foldr_le_const_val {α : Type*} {v₀ : α} (l : List α)
    (heq : ∀ x ∈ l, x = v₀) {p : α → Prop} {inst : ∀ a, Decidable (p a)}
    (hp : p v₀) (f : α → ℕ) :
    l.foldr (fun v acc ↦ @dite ℕ (p v) (inst v) (fun _ ↦ max (f v) acc) (fun _ ↦ acc)) 0 ≤
      f v₀ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a = v₀ := heq a List.mem_cons_self
    subst ha
    simp only [List.foldr_cons, hp, ↓reduceDIte]
    exact max_le le_rfl (ih (fun x hx ↦ heq x (List.mem_cons_of_mem a hx)))

private theorem foldr_const_val {α : Type*} {v₀ : α} {l : List α} (hne : l ≠ [])
    (heq : ∀ x ∈ l, x = v₀) {p : α → Prop} {inst : ∀ a, Decidable (p a)}
    (hp : p v₀) (f : α → ℕ) :
    l.foldr (fun v acc ↦ @dite ℕ (p v) (inst v) (fun _ ↦ max (f v) acc) (fun _ ↦ acc)) 0 =
      f v₀ := by
  have hle := foldr_le_const_val (inst := inst) l heq hp f
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    have ha : a = v₀ := heq a List.mem_cons_self
    subst ha
    have hge : f a ≤ (a :: t).foldr
        (fun v acc ↦ @dite ℕ (p v) (inst v) (fun _ ↦ max (f v) acc) (fun _ ↦ acc)) 0 := by
      simp only [List.foldr_cons, hp, ↓reduceDIte]
      exact le_max_left _ _
    exact le_antisymm hle hge

private theorem mem_eq_gen_of_doubleLog_zero_rep {b : ℕ} (hb : 2 ≤ b)
    {l : List (Fin 1 →₀ ℕ)}
    (hl : ∀ y ∈ l, y ∈ abelianAugSet 1 (doubleLogMacroSet 1 b \ {(b ^ (b ^ 0)) • abelianGen 0}))
    (hsum : l.sum = (b ^ (b ^ 0)) • abelianGen 0) :
    ∀ y ∈ l, y = abelianGen 0 := by
  intro y hy
  have hy_le : y 0 ≤ b := by
    have h1 : y 0 ≤ (l.map (· 0)).sum := List.le_sum_of_mem (List.mem_map_of_mem hy)
    have h2 : l.sum 0 = b := by simp [hsum]
    rwa [← eval_zero_list_sum, h2] at h1
  rcases hl y hy with ⟨i, rfl⟩ | ⟨⟨i, k, rfl⟩, hne⟩
  · fin_cases i
    rfl
  · fin_cases i
    cases k with
    | zero => exact absurd rfl hne
    | succ k' =>
      change ((b ^ (b ^ (k' + 1))) • abelianGen (0 : Fin 1)) 0 ≤ b at hy_le
      simp only [Finsupp.smul_apply, smul_eq_mul, abelianGen_apply, ↓reduceIte, mul_one] at hy_le
      have hpow_gt : b < b ^ (b ^ (k' + 1)) := by
        have hk1 : 1 < b ^ (k' + 1) := by
          have : b ≤ b ^ (k' + 1) := Nat.le_self_pow (by omega) b
          omega
        simpa using Nat.pow_lt_pow_right (by omega : 1 < b) hk1
      omega

/-- At `j = 0`, the macro `m_0 = b^{b^0} = b` (`b ≥ 2`) in `A_1` has wrapped length `b`
(attained uniquely by `b` copies of the primitive generator `a_0 = 1`). -/
theorem abelianWrappedLength_doubleLog_zero {b : ℕ} (hb : 2 ≤ b) :
    abelianWrappedLength 1 (doubleLogMacroSet 1 b) ((b ^ (b ^ 0)) • abelianGen 0) = b := by
  rw [abelianWrappedLength_def]
  apply le_antisymm
  · exact (abelianAugLength_le_of_rep (l := List.replicate b (abelianGen (0 : Fin 1)))
      (fun y hy ↦ by rcases List.mem_replicate.mp hy with ⟨_, rfl⟩; exact Or.inl ⟨0, rfl⟩)
      (by simp)).trans_eq (List.length_replicate)
  · obtain ⟨l, hl, hsum, hlen⟩ := abelianAugLength_spec 1
      (doubleLogMacroSet 1 b \ {(b ^ (b ^ 0)) • abelianGen 0}) ((b ^ (b ^ 0)) • abelianGen 0)
    have hall := mem_eq_gen_of_doubleLog_zero_rep hb hl hsum
    have hlen_sum : (l.map (· 0)).sum = l.length := by
      have hmap : l.map (· 0) = List.replicate l.length 1 := List.ext_getElem (by simp)
        fun i hi₁ hi₂ ↦ by
          simp only [List.getElem_map, List.getElem_replicate]
          rw [hall _ (List.getElem_mem _)]
          simp
      rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]
    have hsum0 : l.sum 0 = b := by simp [hsum]
    rw [eval_zero_list_sum, hlen_sum] at hsum0
    omega

private theorem coord_le_tower_of_doubleLog_succ_rep {b j : ℕ} (hb : 2 ≤ b)
    {l : List (Fin 1 →₀ ℕ)}
    (hl : ∀ y ∈ l,
      y ∈ abelianAugSet 1 (doubleLogMacroSet 1 b \ {(b ^ (b ^ (j + 1))) • abelianGen 0}))
    (hsum : l.sum = (b ^ (b ^ (j + 1))) • abelianGen 0) :
    ∀ y ∈ l, y 0 ≤ b ^ (b ^ j) := by
  intro y hy
  have hy_le : y 0 ≤ b ^ (b ^ (j + 1)) := by
    have h1 : y 0 ≤ (l.map (· 0)).sum := List.le_sum_of_mem (List.mem_map_of_mem hy)
    have h2 : l.sum 0 = b ^ (b ^ (j + 1)) := by simp [hsum]
    rwa [← eval_zero_list_sum, h2] at h1
  rcases hl y hy with ⟨i, rfl⟩ | ⟨⟨i, k, rfl⟩, hne⟩
  · rw [Subsingleton.elim i 0]
    simp only [abelianGen_apply, ↓reduceIte]
    have := two_le_tower b j hb
    omega
  · rw [Subsingleton.elim i 0] at hne hy_le ⊢
    change ((b ^ (b ^ k)) • abelianGen (0 : Fin 1)) 0 ≤ b ^ (b ^ (j + 1)) at hy_le
    simp only [Finsupp.smul_apply, smul_eq_mul, abelianGen_apply, ↓reduceIte, mul_one] at hy_le
    have hk_le : k ≤ j + 1 := (Nat.pow_le_pow_iff_right (by omega : 1 < b)).mp
      ((Nat.pow_le_pow_iff_right (by omega : 1 < b)).mp hy_le)
    have hk_ne : k ≠ j + 1 := fun h ↦ hne (by simp [h])
    change ((b ^ (b ^ k)) • abelianGen (0 : Fin 1)) 0 ≤ b ^ (b ^ j)
    simp only [Finsupp.smul_apply, smul_eq_mul, abelianGen_apply, ↓reduceIte, mul_one]
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

/-- For `j ≥ 0` and `b ≥ 2`, the macro `m_{j+1} = b^{b^{j+1}}` in `A_1` has exact wrapped length
`b ^ (b ^ j * (b - 1))` (attained uniquely by copies of `m_j`). -/
theorem abelianWrappedLength_doubleLog_succ {b : ℕ} (hb : 2 ≤ b) (j : ℕ) :
    abelianWrappedLength 1 (doubleLogMacroSet 1 b) ((b ^ (b ^ (j + 1))) • abelianGen 0) =
      b ^ (b ^ j * (b - 1)) := by
  rw [abelianWrappedLength_def]
  set Q := b ^ (b ^ j * (b - 1))
  set v₀ : Fin 1 →₀ ℕ := (b ^ (b ^ j)) • abelianGen 0
  have hv₀_mem :
      v₀ ∈ abelianAugSet 1 (doubleLogMacroSet 1 b \ {(b ^ (b ^ (j + 1))) • abelianGen 0}) := by
    refine Or.inr ⟨⟨0, j, rfl⟩, fun heq ↦ ?_⟩
    have hev := congrArg (fun w : Fin 1 →₀ ℕ ↦ w 0) heq
    simp only [v₀, Finsupp.smul_apply, smul_eq_mul, abelianGen_apply, ↓reduceIte, mul_one] at hev
    have hlt := Nat.pow_lt_pow_right (by omega : 1 < b)
      (Nat.pow_lt_pow_right (by omega : 1 < b) (Nat.lt_succ_self j))
    rw [Nat.succ_eq_add_one] at hlt
    omega
  apply le_antisymm
  · have hrep := abelianAugLength_le_of_rep (l := List.replicate Q v₀)
      (M := doubleLogMacroSet 1 b \ {(b ^ (b ^ (j + 1))) • abelianGen 0})
      (w := (b ^ (b ^ (j + 1))) • abelianGen 0)
      (fun y hy ↦ (List.mem_replicate.mp hy).2 ▸ hv₀_mem)
      (by
        simp only [v₀, List.sum_replicate, ← mul_smul]
        congr 1
        exact (tower_split b j (by omega)).symm)
    simpa using hrep
  · obtain ⟨l, hl, hsum, hlen⟩ := abelianAugLength_spec 1
      (doubleLogMacroSet 1 b \ {(b ^ (b ^ (j + 1))) • abelianGen 0})
      ((b ^ (b ^ (j + 1))) • abelianGen 0)
    have hcoord := coord_le_tower_of_doubleLog_succ_rep hb hl hsum
    have hsum_le : Q * b ^ (b ^ j) ≤ l.length * b ^ (b ^ j) := by
      calc Q * b ^ (b ^ j) = b ^ (b ^ (j + 1)) := (tower_split b j (by omega)).symm
        _ = l.sum 0 := by simp [hsum]
        _ = (l.map (· 0)).sum := eval_zero_list_sum l
        _ ≤ (l.map (· 0)).length * b ^ (b ^ j) :=
          sum_le_length_mul fun a ha ↦ by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
            exact hcoord y hy
        _ = l.length * b ^ (b ^ j) := by simp
    have hm_pos : 0 < b ^ (b ^ j) := by have := two_le_tower b j hb; omega
    exact hlen ▸ Nat.le_of_mul_le_mul_right hsum_le hm_pos

private theorem mem_eq_prev_of_optimal_doubleLog_succ {b j : ℕ} (hb : 2 ≤ b)
    {l : List (Fin 1 →₀ ℕ)}
    (hl : ∀ y ∈ l,
      y ∈ abelianAugSet 1 (doubleLogMacroSet 1 b \ {(b ^ (b ^ (j + 1))) • abelianGen 0}))
    (hsum : l.sum = (b ^ (b ^ (j + 1))) • abelianGen 0) (hlen : l.length = b ^ (b ^ j * (b - 1))) :
    ∀ y ∈ l, y = (b ^ (b ^ j)) • abelianGen 0 := by
  have hcoord := coord_le_tower_of_doubleLog_succ_rep hb hl hsum
  have hmap_le : ∀ a ∈ l.map (· 0), a ≤ b ^ (b ^ j) := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact hcoord y hy
  have hmap_sum : (l.map (· 0)).sum = (l.map (· 0)).length * b ^ (b ^ j) := by
    rw [← eval_zero_list_sum, hsum, List.length_map, hlen]
    simp only [Finsupp.smul_apply, smul_eq_mul, abelianGen_apply, ↓reduceIte, mul_one]
    exact tower_split b j (by omega)
  intro y hy
  have hy0 : y 0 = b ^ (b ^ j) :=
    eq_of_le_of_sum_eq_length_mul hmap_le hmap_sum (y 0) (List.mem_map_of_mem hy)
  rw [fin1_eq_smul_abelianGen y, hy0]

/-- Recursive monoid depth of `m_j = b^{b^j} • abelianGen 0` in the double-logarithmic regime
(`b ≥ 2`): `abelianDepth 1 (doubleLogMacroSet 1 b) ((b ^ (b ^ j)) • abelianGen 0) = j + 1`. -/
theorem abelianDepth_doubleLog {b : ℕ} (hb : 2 ≤ b) :
    ∀ j : ℕ, abelianDepth 1 (doubleLogMacroSet 1 b) ((b ^ (b ^ j)) • abelianGen 0) = j + 1
  | 0 => by
    let M := doubleLogMacroSet 1 b
    let u : Fin 1 →₀ ℕ := (b ^ (b ^ 0)) • abelianGen 0
    have hu_len : abelianLength u = b := by simp [u]
    have hnot : ¬ (u ∈ abelianGenSet 1 ∨ abelianLength u = 0) := by
      rintro (⟨i, hi⟩ | h0)
      · have h1 : abelianLength (abelianGen i) = 1 := abelianLength_abelianGen i
        rw [hi, hu_len] at h1
        omega
      · omega
    change abelianDepth 1 M u = 1
    rw [abelianDepth_def]
    simp only [hnot, ↓reduceIte]
    let l := Classical.choose (abelianAugLength_spec 1 (M \ {u}) u)
    have hspec := Classical.choose_spec (abelianAugLength_spec 1 (M \ {u}) u)
    have hall := mem_eq_gen_of_doubleLog_zero_rep hb hspec.1 hspec.2.1
    have hfalse : ∀ x ∈ l, ¬ (x ∈ M \ {u} ∧ abelianLength x < abelianLength u) := by
      intro x hx hcond
      rw [hall x hx] at hcond
      obtain ⟨_, k, hk_eq⟩ := hcond.1.1
      have hlen_k := congrArg abelianLength hk_eq
      simp only [abelianLength_abelianGen, abelianLength_smul, mul_one] at hlen_k
      have := two_le_tower b k hb
      omega
    rw [foldr_const_zero l _ hfalse]
  | j + 1 => by
    let M := doubleLogMacroSet 1 b
    let u : Fin 1 →₀ ℕ := (b ^ (b ^ (j + 1))) • abelianGen 0
    let v₀ : Fin 1 →₀ ℕ := (b ^ (b ^ j)) • abelianGen 0
    have hu_len : abelianLength u = b ^ (b ^ (j + 1)) := by simp [u]
    have hv_len : abelianLength v₀ = b ^ (b ^ j) := by simp [v₀]
    have hlt_pow : b ^ (b ^ j) < b ^ (b ^ (j + 1)) :=
      Nat.pow_lt_pow_right (by omega : 1 < b)
        (Nat.pow_lt_pow_right (by omega : 1 < b) (Nat.lt_succ_self j))
    have hge2 : 2 ≤ b ^ (b ^ (j + 1)) := two_le_tower b (j + 1) hb
    have hnot : ¬ (u ∈ abelianGenSet 1 ∨ abelianLength u = 0) := by
      rintro (⟨i, hi⟩ | h0)
      · have h1 : abelianLength (abelianGen i) = 1 := abelianLength_abelianGen i
        rw [hi, hu_len] at h1
        omega
      · omega
    change abelianDepth 1 M u = j + 2
    rw [abelianDepth_def]
    simp only [hnot, ↓reduceIte]
    let l := Classical.choose (abelianAugLength_spec 1 (M \ {u}) u)
    have hspec := Classical.choose_spec (abelianAugLength_spec 1 (M \ {u}) u)
    have hlen_q : l.length = b ^ (b ^ j * (b - 1)) :=
      hspec.2.2.trans (abelianWrappedLength_doubleLog_succ hb j)
    have hq_pos : 0 < b ^ (b ^ j * (b - 1)) := Nat.pos_of_ne_zero (by positivity)
    have hne_nil : l ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hlen_q
      omega
    have hall := mem_eq_prev_of_optimal_doubleLog_succ hb hspec.1 hspec.2.1 hlen_q
    have hp : v₀ ∈ M \ {u} ∧ abelianLength v₀ < abelianLength u := by
      refine ⟨⟨⟨0, j, rfl⟩, fun heq ↦ ?_⟩, by omega⟩
      have := congrArg abelianLength heq
      omega
    rw [foldr_const_val hne_nil hall hp _, abelianDepth_doubleLog hb j]
    omega

/-- Depth at `j = 0` in the double-logarithmic regime: the depth of
`m_0 = b ^ (b ^ 0) • abelianGen 0` (`b ≥ 2`) in `doubleLogMacroSet 1 b` is `1` (and not `0`). -/
theorem abelianDepth_doubleLog_zero {b : ℕ} (hb : 2 ≤ b) :
    abelianDepth 1 (doubleLogMacroSet 1 b) ((b ^ (b ^ 0)) • abelianGen 0) = 1 ∧
      abelianDepth 1 (doubleLogMacroSet 1 b) ((b ^ (b ^ 0)) • abelianGen 0) ≠ 0 :=
  ⟨abelianDepth_doubleLog hb 0, (abelianDepth_doubleLog hb 0).trans_ne one_ne_zero⟩

end DoubleLogMetrics
end Papers.arxiv_2603_20396
