module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kalmanovich, Gabriel Nivasch,
   "All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$", arXiv:2610.38864 (v1),
   https://arxiv.org/abs/2610.38864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38864.Constructions.Cyclotomic

/-!
# Cyclotomic Contagion, Auxiliary Contagion, and Table 1 Constructions

Formalization of Section 6.3 (cyclotomic monotone contagion and auxiliary contagion) and Table 1
(`table_cyc`) of Kalmanovich and Nivasch, *"All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$"*
(`arXiv:2610.38864v1`), verified under standard Lean axioms on canonical `EuclideanGeometry`
carriers:

* **Monotone contagion of $P_{mk} \setminus P_k$**: `isMonotoneContagiousTriangle_cyclotomic_diff`,
  `hasMonotoneContagiousTriangle_cyclotomic_diff`, and `isHeightRigid_cyclotomic_diff` for
  $m \ge 5, k \ge 1$ (note: the source statement writes $P_{km}/P_k$ for the set difference
  $P_{mk} \setminus P_k$).
* **Auxiliary contagion & repetition**: `CycAuxStep`, `IsAuxContagiousPair`, and
  `isMonotoneContagiousTriangle_repeat_cyclic_of_aux` proving that an auxiliary-contagious pair
  $\{i, j\}$ in $A \subseteq P_n$ yields a monotonically contagious triangle
  $\{q_i, q_j, q_{i+n}\}$ in every $r$-fold cyclic repetition ($r \ge 2$).
* **Table 1 (`cycTable1Bits` .. `cycTable12Bits`)**: for all 12 cyclotomic sets in Table 1, we
  verify `IsAllEven`, the exact monotonically contagious triangle in column `M`, the exact
  auxiliary-contagious pair in column `Aux.`, and deduce `IsAllEven`,
  `HasMonotoneContagiousTriangle`, and `IsHeightRigid` for every $(4k+1)$-fold repetition
  ($k \ge 0$).
-/

public section

namespace Papers.arxiv_2610_38864

open EuclideanGeometry

/-! ### Monotone Contagion & Auxiliary Contagion for Cyclotomic Sets -/

section CyclotomicContagion

/-- Single cyclotomic monotone-addition step in $\mathrm{ZMod}\,n$: $U \mapsto U \cup \{z\}$ where
$z \in S \setminus U$ and $w + x = y + z$ in $\mathrm{ZMod}\,n$ for some $w, x, y \in U$ with
$w \ne x$. -/
def CycMonotoneStep {n : ℕ} (S U₁ U₂ : Finset (ZMod n)) : Prop :=
  ∃ z ∈ S, z ∉ U₁ ∧ ∃ y ∈ U₁, ∃ w ∈ U₁, ∃ x ∈ U₁, w ≠ x ∧
    w + x = y + z ∧ U₂ = insert z U₁

/-- Definitional unfolding of `CycMonotoneStep`. -/
theorem cycMonotoneStep_def {n : ℕ} (S U₁ U₂ : Finset (ZMod n)) :
    CycMonotoneStep S U₁ U₂ =
      (∃ z ∈ S, z ∉ U₁ ∧ ∃ y ∈ U₁, ∃ w ∈ U₁, ∃ x ∈ U₁, w ≠ x ∧
        w + x = y + z ∧ U₂ = insert z U₁) := by
  rfl

/-- Characterization of `CycMonotoneStep`. -/
@[simp, grind =]
theorem cycMonotoneStep_iff {n : ℕ} {S U₁ U₂ : Finset (ZMod n)} :
    CycMonotoneStep S U₁ U₂ ↔
      ∃ z ∈ S, z ∉ U₁ ∧ ∃ y ∈ U₁, ∃ w ∈ U₁, ∃ x ∈ U₁, w ≠ x ∧
        w + x = y + z ∧ U₂ = insert z U₁ :=
  Iff.rfl

/-- Bridge lemma: a chain of `CycMonotoneStep`s from a 3-element subset $T_0 \subseteq S$ to $S$
certifies `IsMonotoneContagiousTriangle (cycSet n S) (cycSet n T_0)`. -/
theorem isMonotoneContagiousTriangle_cycSet_of_steps {n : ℕ} [NeZero n]
    {S T₀ : Finset (ZMod n)} (hT₀S : T₀ ⊆ S) (hT₀card : T₀.card = 3)
    (hreach : Relation.ReflTransGen (CycMonotoneStep S) T₀ S) :
    IsMonotoneContagiousTriangle (cycSet n S) (cycSet n T₀) := by
  have hTA : cycSet n T₀ ⊆ cycSet n S := by
    rw [cycSet_def, cycSet_def]
    exact Finset.image_subset_image hT₀S
  have hTcard : (cycSet n T₀).card = 3 := by rw [card_cycSet, hT₀card]
  have hTcol : ¬ Collinear ℝ ((cycSet n T₀ : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rcases Finset.card_eq_three.mp hT₀card with ⟨i, j, k, hij, hik, hjk, rfl⟩
    simp only [cycSet_def, Finset.image_insert, Finset.image_singleton, Finset.coe_insert,
      Finset.coe_singleton]
    exact regGonPt_noncollinear_three hij hik hjk
  rw [isMonotoneContagiousTriangle_iff_reflTransGen_monotoneAddStep hTA hTcard hTcol]
  suffices hgen : ∀ U : Finset (ZMod n),
      Relation.ReflTransGen (CycMonotoneStep S) T₀ U →
      Relation.ReflTransGen (MonotoneAddStep (cycSet n S)) (cycSet n T₀) (cycSet n U) from
    hgen S hreach
  intro U hU
  induction hU with
  | refl => exact Relation.ReflTransGen.refl
  | @tail U₁ _ _ hstep ih =>
    rcases hstep with ⟨z, hzS, hzU, y, hyU, w, hwU, x, hxU, hwx, hsum, rfl⟩
    have hstep_geom : MonotoneAddStep (cycSet n S) (cycSet n U₁) (cycSet n (insert z U₁)) := by
      rw [monotoneAddStep_iff]
      refine ⟨regGonPt n z, by rw [cycSet_def]; exact Finset.mem_image_of_mem _ hzS, ?_,
        regGonPt n y, by rw [cycSet_def]; exact Finset.mem_image_of_mem _ hyU,
        regGonPt n w, by rw [cycSet_def]; exact Finset.mem_image_of_mem _ hwU,
        regGonPt n x, by rw [cycSet_def]; exact Finset.mem_image_of_mem _ hxU,
        fun h ↦ hwx (regGonPt_injective h), ?_, ?_⟩
      · intro hmem
        rw [cycSet_def] at hmem
        rcases Finset.mem_image.mp hmem with ⟨u, hu, huz⟩
        exact hzU (regGonPt_injective huz ▸ hu)
      · have hyz : y ≠ z := fun h ↦ hzU (h ▸ hyU)
        exact (areParallelVec_regGonPt_sub_iff hyz hwx).mpr hsum.symm
      · rw [cycSet_def, cycSet_def, Finset.image_insert]
    exact Relation.ReflTransGen.tail ih hstep_geom

/-- For every $k \ge 1$ and $m \ge 5$, the cyclotomic difference set $A = P_{m k} \setminus P_k$
(`cycDiffSet m k`, removing every $m$-th vertex) has $\{p_1, p_2, p_3\}$ as a monotonically
contagious triangle. -/
theorem isMonotoneContagiousTriangle_cyclotomic_diff {m k : ℕ} (hm : 5 ≤ m) [NeZero m]
    (hk : 1 ≤ k) [NeZero k] :
    IsMonotoneContagiousTriangle (cycDiffSet m k)
      (cycSet (m * k) ({1, 2, 3} : Finset (ZMod (m * k)))) := by
  have : NeZero (m * k) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne k)⟩
  have hN5 : 5 ≤ m * k := by
    have : 5 * 1 ≤ m * k := Nat.mul_le_mul hm hk
    omega
  let S : Finset (ZMod (m * k)) := cycDiffIndices m k
  have hmem_S_of_mod : ∀ t : ℕ, t % m ≠ 0 → ((t : ℕ) : ZMod (m * k)) ∈ S := by
    intro t hmod
    dsimp only [S]
    rw [cycDiffIndices_def, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hsub ↦ ?_⟩
    have hker := (mem_subgonIndices_iff ((t : ℕ) : ZMod (m * k))).mp hsub
    simp only [map_natCast] at hker
    exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff t m).mp hker))
  have h1S : (1 : ZMod (m * k)) ∈ S := by
    simpa using hmem_S_of_mod 1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have h2S : (2 : ZMod (m * k)) ∈ S := by
    simpa using hmem_S_of_mod 2 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have h3S : (3 : ZMod (m * k)) ∈ S := by
    simpa using hmem_S_of_mod 3 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  let T₀ : Finset (ZMod (m * k)) := {1, 2, 3}
  have hT₀S : T₀ ⊆ S := by
    intro x hx
    simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hval2 : ((2 : ZMod (m * k))).val = 2 :=
    ZMod.val_natCast_of_lt (n := m * k) (a := 2) (by omega)
  have hval3 : ((3 : ZMod (m * k))).val = 3 :=
    ZMod.val_natCast_of_lt (n := m * k) (a := 3) (by omega)
  have h12 : (1 : ZMod (m * k)) ≠ 2 := by
    intro h; have hv := congrArg ZMod.val h; rw [ZMod.val_one'' (by omega), hval2] at hv; omega
  have h13 : (1 : ZMod (m * k)) ≠ 3 := by
    intro h; have hv := congrArg ZMod.val h; rw [ZMod.val_one'' (by omega), hval3] at hv; omega
  have h23 : (2 : ZMod (m * k)) ≠ 3 := by
    intro h; have hv := congrArg ZMod.val h; rw [hval2, hval3] at hv; omega
  have hT₀card : T₀.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  let pref : ℕ → Finset (ZMod (m * k)) := fun r ↦ {x ∈ S | x.val < r}
  have h0_not_S : (0 : ZMod (m * k)) ∉ S := by
    dsimp only [S]
    rw [cycDiffIndices_def, Finset.mem_sdiff]
    intro h0; exact h0.2 ((mem_subgonIndices_iff _).mpr (map_zero _))
  have hpref4 : pref 4 = T₀ := by
    ext x
    simp only [pref, T₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxS, hlt⟩
      have hvx : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
      rcases hvx with h0 | h1 | h2 | h3
      · exfalso; exact h0_not_S ((ZMod.val_eq_zero x).mp h0 ▸ hxS)
      · left; exact ZMod.val_injective (m * k) (by rw [h1, ZMod.val_one'' (by omega)])
      · right; left; exact ZMod.val_injective (m * k) (by rw [h2, hval2])
      · right; right; exact ZMod.val_injective (m * k) (by rw [h3, hval3])
    · rintro (rfl | rfl | rfl)
      · exact ⟨h1S, by rw [ZMod.val_one'' (by omega)]; omega⟩
      · exact ⟨h2S, by rw [hval2]; omega⟩
      · exact ⟨h3S, by rw [hval3]; omega⟩
  have hprefN : pref (m * k) = S := by
    ext x
    simp only [pref, Finset.mem_filter, and_iff_left_iff_imp]
    intro _; exact ZMod.val_lt x
  have hno_consec_miss : ∀ t : ℕ, 2 ≤ t → t < m * k →
      (((t - 1 : ℕ) : ZMod (m * k)) ∈ S ∨ ((t - 2 : ℕ) : ZMod (m * k)) ∈ S) := by
    intro t _ _
    by_cases h1 : (t - 1) % m ≠ 0
    · exact Or.inl (hmem_S_of_mod (t - 1) h1)
    · push Not at h1
      right
      apply hmem_S_of_mod (t - 2)
      intro h2
      have hdvd1 : m ∣ (t - 1) := Nat.dvd_of_mod_eq_zero h1
      have hdvd2 : m ∣ (t - 2) := Nat.dvd_of_mod_eq_zero h2
      have hsub : t - 1 - (t - 2) = 1 := by omega
      have hm_le : m ≤ 1 := Nat.le_of_dvd one_pos (hsub ▸ Nat.dvd_sub hdvd1 hdvd2)
      omega
  have hsteps : ∀ r : ℕ, 4 ≤ r → r ≤ m * k →
      Relation.ReflTransGen (CycMonotoneStep S) T₀ (pref r) := by
    intro r hr4 hrN
    induction r with
    | zero => omega
    | succ t ih =>
      by_cases ht4 : t < 4
      · have heq : t + 1 = 4 := by omega
        rw [heq, hpref4]
      · have ht_ge : 4 ≤ t := by omega
        have ht_lt : t < m * k := by omega
        have ih_t := ih ht_ge (by omega)
        let z : ZMod (m * k) := (t : ZMod (m * k))
        have hz_val : z.val = t := ZMod.val_natCast_of_lt ht_lt
        by_cases hzS : z ∈ S
        · have hsucc_eq : pref (t + 1) = insert z (pref t) := by
            ext x
            simp only [pref, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hxS, hlt⟩
              by_cases hxt : x.val = t
              · left; exact ZMod.val_injective (m * k) (hxt.trans hz_val.symm)
              · right; exact ⟨hxS, by omega⟩
            · rintro (rfl | ⟨hxS, hlt⟩)
              · exact ⟨hzS, by omega⟩
              · exact ⟨hxS, by omega⟩
          have hz_not : z ∉ pref t := by
            simp only [pref, Finset.mem_filter, hz_val, lt_self_iff_false, and_false,
              not_false_eq_true]
          have h1_mem : (1 : ZMod (m * k)) ∈ pref t :=
            Finset.mem_filter.mpr ⟨h1S, by rw [ZMod.val_one'' (by omega)]; omega⟩
          have h2_mem : (2 : ZMod (m * k)) ∈ pref t :=
            Finset.mem_filter.mpr ⟨h2S, by rw [hval2]; omega⟩
          have h3_mem : (3 : ZMod (m * k)) ∈ pref t :=
            Finset.mem_filter.mpr ⟨h3S, by rw [hval3]; omega⟩
          have hstep_t : CycMonotoneStep S (pref t) (pref (t + 1)) := by
            by_cases hm1 : ((t - 1 : ℕ) : ZMod (m * k)) ∈ S
            · let u : ZMod (m * k) := ((t - 1 : ℕ) : ZMod (m * k))
              have hu_val : u.val = t - 1 := ZMod.val_natCast_of_lt (by omega)
              have hu_pref : u ∈ pref t := Finset.mem_filter.mpr ⟨hm1, by rw [hu_val]; omega⟩
              have h2u : (2 : ZMod (m * k)) ≠ u := by
                intro heq; have hv := congrArg ZMod.val heq; rw [hval2, hu_val] at hv; omega
              have hsum_eq : (2 : ZMod (m * k)) + u = 1 + z := by
                dsimp only [u, z]
                simpa using congrArg (Nat.cast (R := ZMod (m * k))) (by omega : 2 + (t - 1) = 1 + t)
              exact ⟨z, hzS, hz_not, 1, h1_mem, 2, h2_mem, u, hu_pref, h2u, hsum_eq, hsucc_eq⟩
            · have hm2 : ((t - 2 : ℕ) : ZMod (m * k)) ∈ S :=
                (hno_consec_miss t (by omega) ht_lt).resolve_left hm1
              have ht6 : 6 ≤ t := by
                by_contra hlt6
                exact hm1 (hmem_S_of_mod (t - 1)
                  (by rw [Nat.mod_eq_of_lt (by omega)]; omega))
              let u : ZMod (m * k) := ((t - 2 : ℕ) : ZMod (m * k))
              have hu_val : u.val = t - 2 := ZMod.val_natCast_of_lt (by omega)
              have hu_pref : u ∈ pref t := Finset.mem_filter.mpr ⟨hm2, by rw [hu_val]; omega⟩
              have h3u : (3 : ZMod (m * k)) ≠ u := by
                intro heq; have hv := congrArg ZMod.val heq; rw [hval3, hu_val] at hv; omega
              have hsum_eq : (3 : ZMod (m * k)) + u = 1 + z := by
                dsimp only [u, z]
                simpa using congrArg (Nat.cast (R := ZMod (m * k))) (by omega : 3 + (t - 2) = 1 + t)
              exact ⟨z, hzS, hz_not, 1, h1_mem, 3, h3_mem, u, hu_pref, h3u, hsum_eq, hsucc_eq⟩
          exact Relation.ReflTransGen.tail ih_t hstep_t
        · have hsame : pref (t + 1) = pref t := by
            ext x
            simp only [pref, Finset.mem_filter]
            constructor
            · rintro ⟨hxS, hlt⟩
              refine ⟨hxS, ?_⟩
              by_contra hge
              have hxt : x.val = t := by omega
              exact hzS (ZMod.val_injective (m * k) (hz_val.trans hxt.symm) ▸ hxS)
            · rintro ⟨hxS, hlt⟩; exact ⟨hxS, by omega⟩
          rwa [hsame]
  have hreach_S : Relation.ReflTransGen (CycMonotoneStep S) T₀ S := by
    have hN := hsteps (m * k) (by omega) le_rfl
    rwa [hprefN] at hN
  rw [cycDiffSet_def]
  exact isMonotoneContagiousTriangle_cycSet_of_steps hT₀S hT₀card hreach_S

/-- Every cyclotomic difference set $P_{m k} \setminus P_k$ ($m \ge 5, k \ge 1$) satisfies property
$M$ (`HasMonotoneContagiousTriangle`). -/
theorem hasMonotoneContagiousTriangle_cyclotomic_diff {m k : ℕ} (hm : 5 ≤ m) [NeZero m]
    (hk : 1 ≤ k) [NeZero k] :
    HasMonotoneContagiousTriangle (cycDiffSet m k) :=
  hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_cyclotomic_diff hm hk⟩

/-- Every cyclotomic difference set $P_{m k} \setminus P_k$ ($m \ge 5, k \ge 1$) is height-rigid. -/
theorem isHeightRigid_cyclotomic_diff {m k : ℕ} (hm : 5 ≤ m) [NeZero m]
    (hk : 1 ≤ k) [NeZero k] :
    IsHeightRigid (cycDiffSet m k) :=
  isHeightRigid_of_hasContagiousTriangle
    (hasMonotoneContagiousTriangle_cyclotomic_diff hm hk).hasContagiousTriangle

/-- Seoane-Sepúlveda's $P_{15} \setminus P_3$ has a monotonically contagious triangle. -/
theorem hasMonotoneContagiousTriangle_paco_15_minus_3 :
    HasMonotoneContagiousTriangle (cycDiffSet 5 3) :=
  hasMonotoneContagiousTriangle_cyclotomic_diff le_rfl (by omega)

/-- Seoane-Sepúlveda's $P_{15} \setminus P_3$ is height-rigid. -/
theorem isHeightRigid_paco_15_minus_3 : IsHeightRigid (cycDiffSet 5 3) :=
  isHeightRigid_cyclotomic_diff le_rfl (by omega)

/-- Single auxiliary-contagion addition step: $U \mapsto U \cup \{z\}$ where $z \in S \setminus U$
and $w + x = y + z$ in $\mathrm{ZMod}\,n$ for some $w, x, y \in U$ with $w = x$ allowed. -/
def CycAuxStep {n : ℕ} (S U₁ U₂ : Finset (ZMod n)) : Prop :=
  ∃ z ∈ S, z ∉ U₁ ∧ ∃ y ∈ U₁, ∃ w ∈ U₁, ∃ x ∈ U₁,
    w + x = y + z ∧ U₂ = insert z U₁

/-- Definitional unfolding of `CycAuxStep`. -/
theorem cycAuxStep_def {n : ℕ} (S U₁ U₂ : Finset (ZMod n)) :
    CycAuxStep S U₁ U₂ =
      (∃ z ∈ S, z ∉ U₁ ∧ ∃ y ∈ U₁, ∃ w ∈ U₁, ∃ x ∈ U₁,
        w + x = y + z ∧ U₂ = insert z U₁) := by
  rfl

/-- Characterization of `CycAuxStep`. -/
@[simp, grind =]
theorem cycAuxStep_iff {n : ℕ} {S U₁ U₂ : Finset (ZMod n)} :
    CycAuxStep S U₁ U₂ ↔
      ∃ z ∈ S, z ∉ U₁ ∧ ∃ y ∈ U₁, ∃ w ∈ U₁, ∃ x ∈ U₁,
        w + x = y + z ∧ U₂ = insert z U₁ :=
  Iff.rfl

/-- An unordered pair $\{i, j\} \subseteq S$ ($i \ne j$) is *auxiliary-contagious* in
$S \subseteq \mathrm{ZMod}\,n$ if iterative closure under `CycAuxStep` starting from $\{i, j\}$
reaches all of $S$. -/
def IsAuxContagiousPair {n : ℕ} (S : Finset (ZMod n)) (i j : ZMod n) : Prop :=
  i ∈ S ∧ j ∈ S ∧ i ≠ j ∧
    Relation.ReflTransGen (CycAuxStep S) ({i, j} : Finset (ZMod n)) S

/-- Definitional unfolding of `IsAuxContagiousPair`. -/
theorem isAuxContagiousPair_def {n : ℕ} (S : Finset (ZMod n)) (i j : ZMod n) :
    IsAuxContagiousPair S i j =
      (i ∈ S ∧ j ∈ S ∧ i ≠ j ∧
        Relation.ReflTransGen (CycAuxStep S) ({i, j} : Finset (ZMod n)) S) := by
  rfl

/-- Characterization of `IsAuxContagiousPair`. -/
@[simp, grind =]
theorem isAuxContagiousPair_iff {n : ℕ} {S : Finset (ZMod n)} {i j : ZMod n} :
    IsAuxContagiousPair S i j ↔
      i ∈ S ∧ j ∈ S ∧ i ≠ j ∧
        Relation.ReflTransGen (CycAuxStep S) ({i, j} : Finset (ZMod n)) S :=
  Iff.rfl

private theorem cycMonotoneStep_insert_if_notMem {N : ℕ} {B U : Finset (ZMod N)} {z : ZMod N}
    (hzB : z ∈ B)
    (hstep : z ∉ U → ∃ y ∈ U, ∃ w ∈ U, ∃ x ∈ U, w ≠ x ∧ w + x = y + z) :
    Relation.ReflTransGen (CycMonotoneStep B) U (insert z U) := by
  by_cases hzU : z ∈ U
  · rw [Finset.insert_eq_of_mem hzU]
  · obtain ⟨y, hyU, w, hwU, x, hxU, hwx, hsum⟩ := hstep hzU
    exact Relation.ReflTransGen.single ⟨z, hzB, hzU, y, hyU, w, hwU, x, hxU, hwx, hsum, rfl⟩

/-- If $\{i, j\}$ ($i \ne j$) is an auxiliary-contagious pair in $S \subseteq \mathrm{ZMod}\,n$
and $r \ge 2$, then $\{q_i, q_j, q_{i+n}\}$ is a monotonically contagious triangle in
the $r$-fold cyclic repetition
$B = \mathrm{cycSet}\,(n r)\,(\mathrm{repeatCyclicIndices}\,n\,r\,S) \subseteq P_{n r}$. -/
theorem isMonotoneContagiousTriangle_repeat_cyclic_of_aux {n r : ℕ} [NeZero n]
    (hr : 2 ≤ r) [NeZero r] {S : Finset (ZMod n)} {i j : ZMod n}
    (hAux : IsAuxContagiousPair S i j) :
    IsMonotoneContagiousTriangle
      (cycSet (n * r) (repeatCyclicIndices n r S))
      (cycSet (n * r)
        ({((i.val : ℕ) : ZMod (n * r)),
          ((j.val : ℕ) : ZMod (n * r)),
          ((i.val + n : ℕ) : ZMod (n * r))} : Finset (ZMod (n * r)))) := by
  have : NeZero (n * r) := ⟨Nat.mul_ne_zero (NeZero.ne n) (NeZero.ne r)⟩
  let B : Finset (ZMod (n * r)) := repeatCyclicIndices n r S
  let π : ZMod (n * r) →+* ZMod n := ZMod.castHom (dvd_mul_right n r) (ZMod n)
  rcases hAux with ⟨hiS, hjS, hij, hreach_aux⟩
  let lift : ZMod n → ℕ → ZMod (n * r) := fun a u ↦ ((a.val + u * n : ℕ) : ZMod (n * r))
  have hlift_π : ∀ (a : ZMod n) (u : ℕ), π (lift a u) = a := by
    intro a u; dsimp only [lift, π]
    simp only [Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_natCast,
      ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
  have hlift_mem_B : ∀ {a : ZMod n}, a ∈ S → ∀ u : ℕ, lift a u ∈ B := by
    intro a ha u; dsimp only [B]; rw [mem_repeatCyclicIndices_iff]
    change π (lift a u) ∈ S; rw [hlift_π]; exact ha
  have hlift_val : ∀ (a : ZMod n) {u : ℕ}, u < r → (lift a u).val = a.val + u * n := by
    intro a u hu; dsimp only [lift]; apply ZMod.val_natCast_of_lt
    have := ZMod.val_lt a; nlinarith
  let qi0 : ZMod (n * r) := lift i 0
  let qj0 : ZMod (n * r) := lift j 0
  let qi1 : ZMod (n * r) := lift i 1
  let T₀ : Finset (ZMod (n * r)) := {qi0, qj0, qi1}
  have hqi0_eq : qi0 = ((i.val : ℕ) : ZMod (n * r)) := by simp [qi0, lift]
  have hqj0_eq : qj0 = ((j.val : ℕ) : ZMod (n * r)) := by simp [qj0, lift]
  have hqi1_eq : qi1 = ((i.val + n : ℕ) : ZMod (n * r)) := by simp [qi1, lift]
  have hT₀B : T₀ ⊆ B := by
    intro z hz; simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hlift_mem_B hiS 0
    · exact hlift_mem_B hjS 0
    · exact hlift_mem_B hiS 1
  have hne_i0_j0 : qi0 ≠ qj0 := fun h ↦
    hij (by have hπ := congrArg π h; rwa [hlift_π i 0, hlift_π j 0] at hπ)
  have hne_j0_i1 : qj0 ≠ qi1 := fun h ↦
    hij.symm (by have hπ := congrArg π h; rwa [hlift_π j 0, hlift_π i 1] at hπ)
  have hne_i0_i1 : qi0 ≠ qi1 := by
    intro h; have hv := congrArg ZMod.val h
    have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [hlift_val i (by omega : 0 < r), hlift_val i (by omega : 1 < r)] at hv
    simp only [zero_mul, one_mul, add_zero] at hv; omega
  have hT₀card : T₀.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_i0_j0, hne_i0_i1]),
      Finset.card_insert_of_notMem (by simp [hne_j0_i1]), Finset.card_singleton]
  have hspread_shift : ∀ (U : Finset (ZMod (n * r))) (p₀ p₁ : ZMod (n * r)) (a : ZMod n),
      U ⊆ B → a ∈ S → p₀ ∈ U → p₁ ∈ U → π p₀ ≠ a → p₁ = p₀ + (n : ZMod (n * r)) →
      ∀ z₀ ∈ U, π z₀ = a →
      ∃ U' : Finset (ZMod (n * r)), U ⊆ U' ∧ U' ⊆ B ∧
        (∀ x : ZMod (n * r), π x = a → x ∈ U') ∧
        Relation.ReflTransGen (CycMonotoneStep B) U U' := by
    intro U p₀ p₁ a hUB haS hp₀U hp₁U hp₀a hp₁_eq z₀ hz₀U hz₀a
    let stepSet : ℕ → Finset (ZMod (n * r)) := fun t ↦
      U ∪ (Finset.range (t + 1)).image (fun u : ℕ ↦ z₀ + (u : ZMod (n * r)) * (n : ZMod (n * r)))
    have hstep0 : stepSet 0 = U := by ext x; simp [stepSet, hz₀U]
    have hchain : ∀ t : ℕ,
        stepSet t ⊆ B ∧ Relation.ReflTransGen (CycMonotoneStep B) U (stepSet t) := by
      intro t
      induction t with
      | zero => rw [hstep0]; exact ⟨hUB, Relation.ReflTransGen.refl⟩
      | succ t ih =>
        rcases ih with ⟨htB, htreach⟩
        let z_prev : ZMod (n * r) := z₀ + (t : ZMod (n * r)) * (n : ZMod (n * r))
        let z_next : ZMod (n * r) := z₀ + ((t + 1 : ℕ) : ZMod (n * r)) * (n : ZMod (n * r))
        have hz_prev_mem : z_prev ∈ stepSet t := by
          simp only [stepSet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
          exact Or.inr ⟨t, Nat.lt_succ_self t, rfl⟩
        have hz_next_π : π z_next = a := by
          dsimp only [z_next, π]
          simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, mul_zero, add_zero]
          exact hz₀a
        have hz_next_B : z_next ∈ B := by
          dsimp only [B]; rw [mem_repeatCyclicIndices_iff]
          change π z_next ∈ S; rw [hz_next_π]; exact haS
        have hset_eq : stepSet (t + 1) = insert z_next (stepSet t) := by
          ext x
          simp only [stepSet, Finset.mem_union, Finset.mem_image, Finset.mem_range,
            Finset.mem_insert]
          constructor
          · rintro (hxU | ⟨u, hu, rfl⟩)
            · exact Or.inr (Or.inl hxU)
            · by_cases hut : u = t + 1
              · subst hut; exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨u, by omega, rfl⟩)
          · rintro (rfl | hxU | ⟨u, hu, rfl⟩)
            · exact Or.inr ⟨t + 1, Nat.lt_succ_self _, rfl⟩
            · exact Or.inl hxU
            · exact Or.inr ⟨u, by omega, rfl⟩
        refine ⟨hset_eq ▸ Finset.insert_subset hz_next_B htB, ?_⟩
        rw [hset_eq]
        apply Relation.ReflTransGen.trans htreach
        apply cycMonotoneStep_insert_if_notMem hz_next_B
        intro _
        have hp₁_ne : p₁ ≠ z_prev := by
          intro heq; apply hp₀a
          have hπ1 : π p₁ = π p₀ := by
            rw [hp₁_eq, map_add, map_natCast, ZMod.natCast_self, add_zero]
          have hπ2 : π z_prev = a := by
            dsimp only [z_prev, π]
            simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, mul_zero, add_zero]
            exact hz₀a
          rw [← hπ1, heq, hπ2]
        exact ⟨p₀, Finset.mem_union_left _ hp₀U, p₁, Finset.mem_union_left _ hp₁U, z_prev,
          hz_prev_mem, hp₁_ne, by dsimp only [z_prev, z_next]; rw [hp₁_eq]; push_cast; ring⟩
    refine ⟨stepSet (r - 1), Finset.subset_union_left, (hchain (r - 1)).1, ?_, (hchain (r - 1)).2⟩
    intro x hxa
    have hdiff : x - z₀ ∈ subgonIndices n r :=
      (mem_subgonIndices_iff (x - z₀)).mpr
        (by change π (x - z₀) = 0; rw [map_sub, hxa, hz₀a, sub_self])
    rw [subgonIndices_def, Finset.mem_image] at hdiff
    rcases hdiff with ⟨u, hu, hu_eq⟩
    rw [Finset.mem_range] at hu
    simp only [stepSet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    right
    refine ⟨u, by omega, ?_⟩
    rw [eq_add_of_sub_eq' hu_eq.symm]; push_cast; ring
  have hqi1_shift : qi1 = qi0 + (n : ZMod (n * r)) := by
    dsimp only [qi0, qi1, lift]; push_cast; ring
  obtain ⟨U_j, hT₀_Uj, hUj_B, hUj_all_j, hreach_Uj⟩ :=
    hspread_shift T₀ qi0 qi1 j hT₀B hjS
      (by simp [T₀]) (by simp [T₀])
      (by rw [hlift_π]; exact hij) hqi1_shift
      qj0 (by simp [T₀]) (hlift_π j 0)
  let qj1 : ZMod (n * r) := qj0 + (n : ZMod (n * r))
  have hqj1_π : π qj1 = j := by
    dsimp only [qj1, π]; rw [map_add, hlift_π j 0, map_natCast, ZMod.natCast_self, add_zero]
  obtain ⟨U_ij, hUj_Uij, hUij_B, hUij_all_i, hreach_Uij⟩ :=
    hspread_shift U_j qj0 qj1 i hUj_B hiS
      (hT₀_Uj (by simp [T₀])) (hUj_all_j qj1 hqj1_π)
      (by rw [hlift_π]; exact hij.symm) rfl
      qi0 (hT₀_Uj (by simp [T₀])) (hlift_π i 0)
  have hemulate : ∀ V : Finset (ZMod n),
      Relation.ReflTransGen (CycAuxStep S) ({i, j} : Finset (ZMod n)) V →
      ({i, j} : Finset (ZMod n)) ⊆ V ∧ V ⊆ S ∧
        ∃ U_V : Finset (ZMod (n * r)), T₀ ⊆ U_V ∧ U_V ⊆ B ∧
          (∀ x : ZMod (n * r), π x ∈ V → x ∈ U_V) ∧
          Relation.ReflTransGen (CycMonotoneStep B) T₀ U_V := by
    intro V hV
    induction hV with
    | refl =>
      refine ⟨Finset.Subset.refl _, ?_, U_ij, hT₀_Uj.trans hUj_Uij, hUij_B, ?_,
        hreach_Uj.trans hreach_Uij⟩
      · intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxi | hxj
        · exact hUij_all_i x hxi
        · exact hUj_Uij (hUj_all_j x hxj)
    | tail _ hstep ih =>
      rcases ih with ⟨hijV, hVS, U_V, hT₀_UV, hUV_B, hUV_fib, hreach_UV⟩
      rcases hstep with ⟨z, hzS, hzV, y, hyV, w, hwV, x, hxV, hsum_mod, rfl⟩
      let w' : ZMod (n * r) := lift w 0
      let x' : ZMod (n * r) := lift x 1
      let y' : ZMod (n * r) := lift y 0
      let z' : ZMod (n * r) := w' + x' - y'
      have hw'_mem : w' ∈ U_V := hUV_fib w' (by rw [hlift_π]; exact hwV)
      have hx'_mem : x' ∈ U_V := hUV_fib x' (by rw [hlift_π]; exact hxV)
      have hy'_mem : y' ∈ U_V := hUV_fib y' (by rw [hlift_π]; exact hyV)
      have hw'_ne_x' : w' ≠ x' := by
        intro heq; have hv := congrArg ZMod.val heq
        rw [hlift_val w (by omega : 0 < r), hlift_val x (by omega : 1 < r)] at hv
        have := ZMod.val_lt w; omega
      have hz'_π : π z' = z := by
        dsimp only [z']
        rw [map_sub, map_add, hlift_π, hlift_π, hlift_π, hsum_mod, add_sub_cancel_left]
      have hz'_B : z' ∈ B := by
        dsimp only [B]; rw [mem_repeatCyclicIndices_iff]; change π z' ∈ S; rw [hz'_π]; exact hzS
      have hreach_z' : Relation.ReflTransGen (CycMonotoneStep B) U_V (insert z' U_V) :=
        cycMonotoneStep_insert_if_notMem hz'_B fun _ ↦
          ⟨y', hy'_mem, w', hw'_mem, x', hx'_mem, hw'_ne_x', by dsimp only [z']; ring⟩
      have hins_B : insert z' U_V ⊆ B := Finset.insert_subset hz'_B hUV_B
      have hz_ne_i : z ≠ i := fun h ↦ hzV (h ▸ hijV (Finset.mem_insert_self i {j}))
      obtain ⟨U_next, hins_Unext, hUnext_B, hUnext_z, hreach_next⟩ :=
        hspread_shift (insert z' U_V) qi0 qi1 z hins_B hzS
          (Finset.mem_insert_of_mem (hT₀_UV (by simp [T₀])))
          (Finset.mem_insert_of_mem (hT₀_UV (by simp [T₀])))
          (by rw [hlift_π]; exact hz_ne_i.symm) hqi1_shift
          z' (Finset.mem_insert_self _ _) hz'_π
      refine ⟨hijV.trans (Finset.subset_insert _ _), Finset.insert_subset hzS hVS, U_next,
        hT₀_UV.trans ((Finset.subset_insert _ _).trans hins_Unext), hUnext_B, ?_,
        (hreach_UV.trans hreach_z').trans hreach_next⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with huz | huV
      · exact hUnext_z u huz
      · exact hins_Unext (Finset.mem_insert_of_mem (hUV_fib u huV))
  obtain ⟨_, _, U_S, _, hUS_B, hUS_all, hreach_US⟩ := hemulate S hreach_aux
  have hUS_eq : U_S = B :=
    Finset.Subset.antisymm hUS_B fun x hx ↦ hUS_all x ((mem_repeatCyclicIndices_iff x).mp hx)
  rw [hUS_eq] at hreach_US
  have hT₀_target : T₀ =
      ({((i.val : ℕ) : ZMod (n * r)),
        ((j.val : ℕ) : ZMod (n * r)),
        ((i.val + n : ℕ) : ZMod (n * r))} : Finset (ZMod (n * r))) := by
    rw [← hqi0_eq, ← hqj0_eq, ← hqi1_eq]
  rw [← hT₀_target]
  exact isMonotoneContagiousTriangle_cycSet_of_steps hT₀B hT₀card hreach_US

/-- If $S \subseteq \mathrm{ZMod}\,n$ contains an auxiliary-contagious pair, then for
every $r \ge 2$ the $r$-fold repetition of $S$ in $P_{n r}$ satisfies property $M$. -/
theorem hasMonotoneContagiousTriangle_repeat_cyclic_of_aux {n r : ℕ} [NeZero n]
    (hr : 2 ≤ r) [NeZero r] {S : Finset (ZMod n)} {i j : ZMod n}
    (hAux : IsAuxContagiousPair S i j) :
    HasMonotoneContagiousTriangle (cycSet (n * r) (repeatCyclicIndices n r S)) :=
  hasMonotoneContagiousTriangle_iff.mpr
    ⟨_, isMonotoneContagiousTriangle_repeat_cyclic_of_aux hr hAux⟩

/-- If $S \subseteq \mathrm{ZMod}\,n$ contains an auxiliary-contagious pair, then for
every $r \ge 2$ the $r$-fold repetition of $S$ in $P_{n r}$ is height-rigid. -/
theorem isHeightRigid_repeat_cyclic_of_aux {n r : ℕ} [NeZero n]
    (hr : 2 ≤ r) [NeZero r] {S : Finset (ZMod n)} {i j : ZMod n}
    (hAux : IsAuxContagiousPair S i j) :
    IsHeightRigid (cycSet (n * r) (repeatCyclicIndices n r S)) :=
  isHeightRigid_of_hasContagiousTriangle
    (hasMonotoneContagiousTriangle_repeat_cyclic_of_aux hr hAux).hasContagiousTriangle

/-- Master repetition package: if a binary word $v : \mathrm{Fin}\,n \to \mathrm{Bool}$
encodes an all-even cyclotomic set, has a monotonically contagious triangle, and has an
auxiliary-contagious pair, then for every $k \ge 0$, its $(4k + 1)$-fold repetition $v^{4k+1}$ is
all-even, has a monotonically contagious triangle, and is height-rigid. -/
theorem cycSetOfBits_repeat_four_mul_add_one_package {n : ℕ} [NeZero n]
    (v : Fin n → Bool) (hAE : IsAllEven (cycSetOfBits v))
    (hM : HasMonotoneContagiousTriangle (cycSetOfBits v))
    {i j : ZMod n} (hAux : IsAuxContagiousPair (bitIndices v) i j) (k : ℕ) :
    IsAllEven (cycSetOfBits (repeatBits (4 * k + 1) v)) ∧
      HasMonotoneContagiousTriangle (cycSetOfBits (repeatBits (4 * k + 1) v)) ∧
      IsHeightRigid (cycSetOfBits (repeatBits (4 * k + 1) v)) := by
  have hAE_rep : IsAllEven (cycSetOfBits (repeatBits (4 * k + 1) v)) :=
    isAllEven_cycSetOfBits_repeatBits v hAE k
  have hM_rep : HasMonotoneContagiousTriangle (cycSetOfBits (repeatBits (4 * k + 1) v)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have : NeZero (4 * 0 + 1) := ⟨by omega⟩
      have heq : cycSetOfBits (repeatBits (4 * 0 + 1) v) = cycSetOfBits v := by
        have h1 : 4 * 0 + 1 = 1 := rfl
        rw [h1, cycSetOfBits_repeatBits, cycSetOfBits_def]
        ext p
        rw [cycSet_def, cycSet_def, Finset.mem_image, Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hxS := (mem_repeatCyclicIndices_iff x).mp hx
          set y : ZMod n := ZMod.castHom (dvd_mul_right n 1) (ZMod n) x
          refine ⟨y, hxS, ?_⟩
          have hval : y.val = x.val := by
            have hcast : y = ((x.val : ℕ) : ZMod n) := by
              dsimp only [y]
              conv_lhs => rw [← ZMod.natCast_zmod_val x]
              simp
            have hlt : x.val < n := (ZMod.val_lt x).trans_eq (Nat.mul_one n)
            rw [hcast, ZMod.val_natCast_of_lt hlt]
          ext idx; fin_cases idx <;>
            simp [regGonPt_apply_zero, regGonPt_apply_one, hval]
        · rintro ⟨y, hy, rfl⟩
          let x : ZMod (n * 1) := ((y.val : ℕ) : ZMod (n * 1))
          have hx_val : x.val = y.val :=
            ZMod.val_natCast_of_lt ((ZMod.val_lt y).trans_eq (Nat.mul_one n).symm)
          have hx_mem : x ∈ repeatCyclicIndices n 1 (bitIndices v) := by
            rw [mem_repeatCyclicIndices_iff]
            dsimp only [x]
            simp only [map_natCast, ZMod.natCast_zmod_val]
            exact hy
          refine ⟨x, hx_mem, ?_⟩
          ext idx; fin_cases idx <;>
            simp [regGonPt_apply_zero, regGonPt_apply_one, hx_val]
      rwa [heq]
    · have : NeZero (4 * k + 1) := ⟨by omega⟩
      rw [cycSetOfBits_repeatBits]
      exact hasMonotoneContagiousTriangle_repeat_cyclic_of_aux (by omega) hAux
  exact ⟨hAE_rep, hM_rep, isHeightRigid_of_hasContagiousTriangle hM_rep.hasContagiousTriangle⟩

end CyclotomicContagion

/-! ### Executable Bool Certificates and Table 1 (`table_cyc`) -/

section Table1Checkers

private def sym2Rep {n : ℕ} (d i : ZMod n) : ℕ :=
  min i.val (d - i).val

private theorem sym2Rep_eq_iff {n : ℕ} [NeZero n] (d i j : ZMod n) :
    sym2Rep d i = sym2Rep d j ↔ (s(i, d - i) : Sym2 (ZMod n)) = s(j, d - j) := by
  unfold sym2Rep
  rw [Sym2.eq_iff]
  constructor
  · intro hmin
    have hcases_i : min i.val (d - i).val = i.val ∨ min i.val (d - i).val = (d - i).val :=
      min_choice _ _
    have hcases_j : min j.val (d - j).val = j.val ∨ min j.val (d - j).val = (d - j).val :=
      min_choice _ _
    rcases hcases_i with hi | hi <;> rcases hcases_j with hj | hj
    · rw [hi, hj] at hmin
      have hij : i = j := ZMod.val_injective n hmin
      subst hij; left; exact ⟨rfl, rfl⟩
    · rw [hi, hj] at hmin
      have hij : i = d - j := ZMod.val_injective n hmin
      right; refine ⟨hij, ?_⟩; rw [hij]; ring
    · rw [hi, hj] at hmin
      have hij : d - i = j := ZMod.val_injective n hmin
      right; refine ⟨?_, hij⟩; rw [← hij]; ring
    · rw [hi, hj] at hmin
      have hij : d - i = d - j := ZMod.val_injective n hmin
      have hij' : i = j := by linear_combination -hij
      subst hij'; left; exact ⟨rfl, rfl⟩
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · rfl
    · have hsub : d - (d - j) = j := by ring
      rw [hsub, min_comm]

private def checkAllEvenBits {n : ℕ} (v : Fin n → Bool) : Bool :=
  let S := (List.finRange n).filter v
  decide (0 < S.length) &&
    decide (S.length % 2 = 0) &&
    (List.finRange n).all fun d : Fin n ↦
      let reps := (S.map fun i ↦ sym2Rep (d.1 : ZMod n) (i.1 : ZMod n)).dedup
      decide (reps.length % 2 = 0)

private theorem mem_bitIndices_iff_val {n : ℕ} [NeZero n] (v : Fin n → Bool) (x : ZMod n) :
    x ∈ bitIndices v ↔ v ⟨x.val, ZMod.val_lt x⟩ = true := by
  rw [bitIndices_def, Finset.mem_image]
  constructor
  · rintro ⟨idx, hidx, rfl⟩
    rw [Finset.mem_filter] at hidx
    have hval : ((idx.1 : ℕ) : ZMod n).val = idx.1 := ZMod.val_natCast_of_lt idx.2
    have hfin : (⟨((idx.1 : ℕ) : ZMod n).val, ZMod.val_lt _⟩ : Fin n) = idx := Fin.ext hval
    rw [hfin]
    exact hidx.2
  · intro hx
    exact ⟨⟨x.val, ZMod.val_lt x⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, ZMod.natCast_zmod_val x⟩

private theorem bitIndices_eq_toFinset_filter {n : ℕ} [NeZero n] (v : Fin n → Bool) :
    bitIndices v = (((List.finRange n).filter v).map fun i : Fin n ↦ (i.1 : ZMod n)).toFinset := by
  ext x
  rw [mem_bitIndices_iff_val, List.mem_toFinset, List.mem_map]
  constructor
  · intro hx
    exact ⟨⟨x.val, ZMod.val_lt x⟩,
      List.mem_filter.mpr ⟨List.mem_finRange _, hx⟩, ZMod.natCast_zmod_val x⟩
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_filter] at hi
    have hval : ((i.1 : ℕ) : ZMod n).val = i.1 := ZMod.val_natCast_of_lt i.2
    have hfin : (⟨((i.1 : ℕ) : ZMod n).val, ZMod.val_lt _⟩ : Fin n) = i := Fin.ext hval
    rw [hfin]
    exact hi.2

private theorem card_bitIndices_eq_filter_length {n : ℕ} [NeZero n] (v : Fin n → Bool) :
    (bitIndices v).card = ((List.finRange n).filter v).length := by
  rw [bitIndices_eq_toFinset_filter]
  have hnodup :
      ((((List.finRange n).filter v).map fun i : Fin n ↦ (i.1 : ZMod n))).Nodup := by
    refine List.Nodup.map ?_ ((List.nodup_finRange n).filter v)
    intro i j hij
    dsimp only at hij
    apply Fin.ext
    have hi : ((i.1 : ℕ) : ZMod n).val = i.1 := ZMod.val_natCast_of_lt i.2
    have hj : ((j.1 : ℕ) : ZMod n).val = j.1 := ZMod.val_natCast_of_lt j.2
    rw [← hi, ← hj, hij]
  rw [List.toFinset_card_of_nodup hnodup, List.length_map]

private theorem isAllEven_cycSetOfBits_of_check {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    (v : Fin n → Bool) (hok : checkAllEvenBits v = true) :
    IsAllEven (cycSetOfBits v) := by
  unfold checkAllEvenBits at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨hlen_pos, hlen_even⟩, hall⟩
  have hcard : (bitIndices v).card = ((List.finRange n).filter v).length :=
    card_bitIndices_eq_filter_length v
  have hNe : (bitIndices v).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hEven : Even (bitIndices v).card := by
    rw [hcard, Nat.even_iff]; exact hlen_even
  rw [cycSetOfBits_def]
  refine (isAllEven_cycSet_iff hn hEven hNe).mpr fun d ↦ ?_
  let dFin : Fin n := ⟨d.val, ZMod.val_lt d⟩
  have hd_cast : ((dFin.1 : ℕ) : ZMod n) = d := ZMod.natCast_zmod_val d
  have hd_even := hall dFin (List.mem_finRange dFin)
  rw [hd_cast] at hd_even
  set S_list := (List.finRange n).filter v
  set reps := (S_list.map fun i ↦ sym2Rep d (i.1 : ZMod n)).dedup
  have hreps_nodup : reps.Nodup := List.nodup_dedup _
  have hreps_len : reps.toFinset.card = reps.length := List.toFinset_card_of_nodup hreps_nodup
  have htoFinset_dedup :
      reps.toFinset = (S_list.map fun i ↦ sym2Rep d (i.1 : ZMod n)).toFinset := by
    ext r
    simp only [reps, List.mem_toFinset, List.mem_dedup]
  have himage_eq :
      (S_list.map fun i ↦ sym2Rep d (i.1 : ZMod n)).toFinset =
        (bitIndices v).image (fun x ↦ sym2Rep d x) := by
    rw [bitIndices_eq_toFinset_filter]
    ext r
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(i.1 : ZMod n), ⟨i, hi, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
  have hcard_bij :
      ((bitIndices v).image (fun x ↦ s(x, d - x))).card =
        ((bitIndices v).image (fun x ↦ sym2Rep d x)).card := by
    refine Finset.card_bij
      (fun p hp ↦
        let x := (Finset.mem_image.mp hp).choose
        sym2Rep d x)
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun r hr ↦ ?_)
    · exact Finset.mem_image_of_mem _ (Finset.mem_image.mp hp).choose_spec.1
    · have hx₁ := (Finset.mem_image.mp hp₁).choose_spec
      have hx₂ := (Finset.mem_image.mp hp₂).choose_spec
      rw [← hx₁.2, ← hx₂.2]
      exact (sym2Rep_eq_iff d _ _).mp heq
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      refine ⟨s(x, d - x), Finset.mem_image_of_mem _ hx, ?_⟩
      have hspec :=
        (Finset.mem_image.mp (Finset.mem_image_of_mem (fun y ↦ s(y, d - y)) hx)).choose_spec
      exact (sym2Rep_eq_iff d _ _).mpr hspec.2
  rw [hcard_bij, ← himage_eq, ← htoFinset_dedup, hreps_len, Nat.even_iff]
  exact hd_even

/-- Step trace `(z, y, w, x)` for monotone contagion (`w ≠ x` and `w + x = y + z` in `ZMod n`). -/
private def validMonotoneTrace {n : ℕ} [NeZero n] (v : Fin n → Bool)
    (init : List (ZMod n)) (steps : List (ZMod n × ZMod n × ZMod n × ZMod n)) :
    Option (List (ZMod n)) :=
  if init.Nodup && init.all (fun a ↦ v ⟨a.val, ZMod.val_lt a⟩) then
    steps.foldlM
      (fun U (z, y, w, x) ↦
        if v ⟨z.val, ZMod.val_lt z⟩ && decide (z ∉ U) &&
           decide (y ∈ U) && decide (w ∈ U) && decide (x ∈ U) &&
           decide (w ≠ x) && decide (w + x = y + z) then
          some (z :: U)
        else
          none)
      init
  else
    none

private def checkMonotoneTriangle {n : ℕ} [NeZero n] (v : Fin n → Bool)
    (a b c : ZMod n) (steps : List (ZMod n × ZMod n × ZMod n × ZMod n)) : Bool :=
  match validMonotoneTrace v [a, b, c] steps with
  | none => false
  | some finalU =>
    decide ([a, b, c].length = 3) &&
      (List.finRange n).all fun idx : Fin n ↦
        v idx == decide ((idx.1 : ZMod n) ∈ finalU)

private theorem foldlM_monotoneTrace_sound {n : ℕ} [NeZero n] (v : Fin n → Bool)
    (steps : List (ZMod n × ZMod n × ZMod n × ZMod n)) :
    ∀ (U finalU : List (ZMod n)),
      (∀ u ∈ U, u ∈ bitIndices v) →
      steps.foldlM
        (fun U (z, y, w, x) ↦
          if v ⟨z.val, ZMod.val_lt z⟩ && decide (z ∉ U) &&
             decide (y ∈ U) && decide (w ∈ U) && decide (x ∈ U) &&
             decide (w ≠ x) && decide (w + x = y + z) then
            some (z :: U)
          else
            none) U = some finalU →
      (∀ u ∈ finalU, u ∈ bitIndices v) ∧
        Relation.ReflTransGen (CycMonotoneStep (bitIndices v)) U.toFinset finalU.toFinset := by
  induction steps with
  | nil =>
    intro U finalU hU hEq
    change some U = some finalU at hEq
    injection hEq with hEq'
    subst hEq'
    exact ⟨hU, Relation.ReflTransGen.refl⟩
  | cons step rest ih =>
    rcases step with ⟨z, y, w, x⟩
    intro U finalU hU hEq
    simp only [List.foldlM_cons] at hEq
    split_ifs at hEq with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨hzv, hzU⟩, hyU⟩, hwU⟩, hxU⟩, hwx⟩, hsum⟩
      have hzS : z ∈ bitIndices v := (mem_bitIndices_iff_val v z).mpr hzv
      have hU' : ∀ u ∈ z :: U, u ∈ bitIndices v := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hzS
        · exact hU u hu
      obtain ⟨hfinalS, hrest⟩ := ih (z :: U) finalU hU' hEq
      have hstep : CycMonotoneStep (bitIndices v) U.toFinset (z :: U).toFinset :=
        ⟨z, hzS, by simpa using hzU, y, List.mem_toFinset.mpr hyU,
          w, List.mem_toFinset.mpr hwU, x, List.mem_toFinset.mpr hxU,
          hwx, hsum, by simp⟩
      exact ⟨hfinalS, Relation.ReflTransGen.head hstep hrest⟩
    · simp at hEq

private theorem isMonotoneContagiousTriangle_of_check {n : ℕ} [NeZero n] (v : Fin n → Bool)
    (a b c : ZMod n) (steps : List (ZMod n × ZMod n × ZMod n × ZMod n))
    (hok : checkMonotoneTriangle v a b c steps = true) :
    IsMonotoneContagiousTriangle (cycSetOfBits v)
      (cycSet n ({a, b, c} : Finset (ZMod n))) := by
  unfold checkMonotoneTriangle validMonotoneTrace at hok
  split at hok
  · simp at hok
  · rename_i finalU htrace
    split_ifs at htrace with hinit
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hinit hok
    rcases hinit with ⟨hnodup, hinit_mem⟩
    have hU0_sub : ∀ u ∈ [a, b, c], u ∈ bitIndices v := fun u hu ↦
      (mem_bitIndices_iff_val v u).mpr (hinit_mem u hu)
    obtain ⟨hfinal_sub, hreach⟩ :=
      foldlM_monotoneTrace_sound v steps [a, b, c] finalU hU0_sub htrace
    have hT₀_eq : ([a, b, c] : List (ZMod n)).toFinset = ({a, b, c} : Finset (ZMod n)) := by
      ext x; simp
    have hT₀_card : ({a, b, c} : Finset (ZMod n)).card = 3 := by
      rw [← hT₀_eq, List.toFinset_card_of_nodup hnodup]; rfl
    have hT₀S : ({a, b, c} : Finset (ZMod n)) ⊆ bitIndices v := by
      intro x hx; rw [← hT₀_eq, List.mem_toFinset] at hx; exact hU0_sub x hx
    have hfinal_eq : finalU.toFinset = bitIndices v := by
      apply Finset.Subset.antisymm
      · intro x hx; exact hfinal_sub x (List.mem_toFinset.mp hx)
      · intro x hx
        have hxv : v ⟨x.val, ZMod.val_lt x⟩ = true := (mem_bitIndices_iff_val v x).mp hx
        have hall := hok.2 ⟨x.val, ZMod.val_lt x⟩ (List.mem_finRange _)
        simp only [beq_iff_eq] at hall
        rw [hxv] at hall
        have hx_cast : (((x.val : ℕ) : ZMod n)) = x := ZMod.natCast_zmod_val x
        have hmem : x ∈ finalU := by
          have := of_decide_eq_true hall.symm
          rwa [hx_cast] at this
        exact List.mem_toFinset.mpr hmem
    rw [hT₀_eq, hfinal_eq] at hreach
    rw [cycSetOfBits_def]
    exact isMonotoneContagiousTriangle_cycSet_of_steps hT₀S hT₀_card hreach

/-- Step trace `(z, y, w, x)` for auxiliary contagion (`w = x` allowed, `w + x = y + z`). -/
private def checkAuxPair {n : ℕ} [NeZero n] (v : Fin n → Bool)
    (a b : ZMod n) (steps : List (ZMod n × ZMod n × ZMod n × ZMod n)) : Bool :=
  let init := [a, b]
  let traceOpt :=
    if init.Nodup && init.all (fun u ↦ v ⟨u.val, ZMod.val_lt u⟩) then
      steps.foldlM
        (fun U (z, y, w, x) ↦
          if v ⟨z.val, ZMod.val_lt z⟩ && decide (z ∉ U) &&
             decide (y ∈ U) && decide (w ∈ U) && decide (x ∈ U) &&
             decide (w + x = y + z) then
            some (z :: U)
          else
            none)
        init
    else
      none
  match traceOpt with
  | none => false
  | some finalU =>
    (List.finRange n).all fun idx : Fin n ↦
      v idx == decide ((idx.1 : ZMod n) ∈ finalU)

private theorem foldlM_auxTrace_sound {n : ℕ} [NeZero n] (v : Fin n → Bool)
    (steps : List (ZMod n × ZMod n × ZMod n × ZMod n)) :
    ∀ (U finalU : List (ZMod n)),
      (∀ u ∈ U, u ∈ bitIndices v) →
      steps.foldlM
        (fun U (z, y, w, x) ↦
          if v ⟨z.val, ZMod.val_lt z⟩ && decide (z ∉ U) &&
             decide (y ∈ U) && decide (w ∈ U) && decide (x ∈ U) &&
             decide (w + x = y + z) then
            some (z :: U)
          else
            none) U = some finalU →
      (∀ u ∈ finalU, u ∈ bitIndices v) ∧
        Relation.ReflTransGen (CycAuxStep (bitIndices v)) U.toFinset finalU.toFinset := by
  induction steps with
  | nil =>
    intro U finalU hU hEq
    change some U = some finalU at hEq
    injection hEq with hEq'
    subst hEq'
    exact ⟨hU, Relation.ReflTransGen.refl⟩
  | cons step rest ih =>
    rcases step with ⟨z, y, w, x⟩
    intro U finalU hU hEq
    simp only [List.foldlM_cons] at hEq
    split_ifs at hEq with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨hzv, hzU⟩, hyU⟩, hwU⟩, hxU⟩, hsum⟩
      have hzS : z ∈ bitIndices v := (mem_bitIndices_iff_val v z).mpr hzv
      have hU' : ∀ u ∈ z :: U, u ∈ bitIndices v := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hzS
        · exact hU u hu
      obtain ⟨hfinalS, hrest⟩ := ih (z :: U) finalU hU' hEq
      have hstep : CycAuxStep (bitIndices v) U.toFinset (z :: U).toFinset :=
        ⟨z, hzS, by simpa using hzU, y, List.mem_toFinset.mpr hyU,
          w, List.mem_toFinset.mpr hwU, x, List.mem_toFinset.mpr hxU,
          hsum, by simp⟩
      exact ⟨hfinalS, Relation.ReflTransGen.head hstep hrest⟩
    · simp at hEq

private theorem isAuxContagiousPair_of_check {n : ℕ} [NeZero n] (v : Fin n → Bool)
    (a b : ZMod n) (steps : List (ZMod n × ZMod n × ZMod n × ZMod n))
    (hok : checkAuxPair v a b steps = true) :
    IsAuxContagiousPair (bitIndices v) a b := by
  unfold checkAuxPair at hok
  dsimp only at hok
  split at hok
  · simp at hok
  · rename_i finalU htrace
    split_ifs at htrace with hinit
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hinit hok
    rcases hinit with ⟨hnodup, hinit_mem⟩
    have hU0_sub : ∀ u ∈ [a, b], u ∈ bitIndices v := fun u hu ↦
      (mem_bitIndices_iff_val v u).mpr (hinit_mem u hu)
    obtain ⟨hfinal_sub, hreach⟩ := foldlM_auxTrace_sound v steps [a, b] finalU hU0_sub htrace
    have hab : a ≠ b := by simpa using hnodup
    have hP_eq : ([a, b] : List (ZMod n)).toFinset = ({a, b} : Finset (ZMod n)) := by
      ext x; simp
    have hfinal_eq : finalU.toFinset = bitIndices v := by
      apply Finset.Subset.antisymm
      · intro x hx; exact hfinal_sub x (List.mem_toFinset.mp hx)
      · intro x hx
        have hxv : v ⟨x.val, ZMod.val_lt x⟩ = true := (mem_bitIndices_iff_val v x).mp hx
        have hall := hok ⟨x.val, ZMod.val_lt x⟩ (List.mem_finRange _)
        simp only [beq_iff_eq] at hall
        rw [hxv] at hall
        have hx_cast : (((x.val : ℕ) : ZMod n)) = x := ZMod.natCast_zmod_val x
        have hmem : x ∈ finalU := by
          have := of_decide_eq_true hall.symm
          rwa [hx_cast] at this
        exact List.mem_toFinset.mpr hmem
    rw [hP_eq, hfinal_eq] at hreach
    exact ⟨hU0_sub a (by simp), hU0_sub b (by simp), hab, hreach⟩

end Table1Checkers

section Table1Sets

/-- Decode a binary string of `'0'`/`'1'` characters into a bit vector `Fin n → Bool`. -/
def bitsOfString (n : ℕ) (s : String) : Fin n → Bool :=
  fun i ↦ (s.toList.map (· == '1')).getD i.1 false

theorem bitsOfString_def (n : ℕ) (s : String) :
    bitsOfString n s = fun i ↦ (s.toList.map (· == '1')).getD i.1 false := by
  rfl

@[simp]
theorem bitsOfString_apply (n : ℕ) (s : String) (i : Fin n) :
    bitsOfString n s i = (s.toList.map (· == '1')).getD i.1 false := by
  rfl

/-! #### Row 1: `0001110110111` ($n = 13$, size $8$, $M = \{3,4,7\}$, $\mathrm{Aux.} = \{3,4\}$) -/

/-- Cyclotomic binary word `0001110110111` ($n = 13$, size $8$). -/
def cycTable1Bits : Fin 13 → Bool := bitsOfString 13 "0001110110111"

theorem cycTable1Bits_def : cycTable1Bits = bitsOfString 13 "0001110110111" := by rfl

theorem isAllEven_cycTable1 : IsAllEven (cycSetOfBits cycTable1Bits) :=
  isAllEven_cycSetOfBits_of_check (by omega) cycTable1Bits
    (by rw [cycTable1Bits_def, bitsOfString_def]; decide)

theorem isMonotoneContagiousTriangle_cycTable1 :
    IsMonotoneContagiousTriangle (cycSetOfBits cycTable1Bits)
      (cycSet 13 ({3, 4, 7} : Finset (ZMod 13))) :=
  isMonotoneContagiousTriangle_of_check cycTable1Bits 3 4 7
    [(8, 3, 4, 7), (5, 7, 4, 8), (10, 3, 8, 5), (11, 3, 4, 10), (12, 3, 4, 11)]
    (by rw [cycTable1Bits_def, bitsOfString_def]; decide)

theorem isAuxContagiousPair_cycTable1 :
    IsAuxContagiousPair (bitIndices cycTable1Bits) 3 4 :=
  isAuxContagiousPair_of_check cycTable1Bits 3 4
    [(5, 3, 4, 4), (7, 3, 5, 5), (8, 3, 4, 7), (10, 3, 5, 8), (11, 3, 4, 10), (12, 3, 4, 11)]
    (by rw [cycTable1Bits_def, bitsOfString_def]; decide)

theorem cycTable1_repeat_package (k : ℕ) :
    IsAllEven (cycSetOfBits (repeatBits (4 * k + 1) cycTable1Bits)) ∧
      HasMonotoneContagiousTriangle (cycSetOfBits (repeatBits (4 * k + 1) cycTable1Bits)) ∧
      IsHeightRigid (cycSetOfBits (repeatBits (4 * k + 1) cycTable1Bits)) :=
  cycSetOfBits_repeat_four_mul_add_one_package cycTable1Bits isAllEven_cycTable1
    (hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_cycTable1⟩)
    isAuxContagiousPair_cycTable1 k

/-! #### `0010100111111` ($n = 13$, size $8$, $M = \{2,4,7\}$, $\mathrm{Aux.} = \{2,7\}$) -/

/-- Cyclotomic binary word `0010100111111` ($n = 13$, size $8$). -/
def cycTable2Bits : Fin 13 → Bool := bitsOfString 13 "0010100111111"

theorem cycTable2Bits_def : cycTable2Bits = bitsOfString 13 "0010100111111" := by rfl

theorem isAllEven_cycTable2 : IsAllEven (cycSetOfBits cycTable2Bits) :=
  isAllEven_cycSetOfBits_of_check (by omega) cycTable2Bits
    (by rw [cycTable2Bits_def, bitsOfString_def]; decide)

theorem isMonotoneContagiousTriangle_cycTable2 :
    IsMonotoneContagiousTriangle (cycSetOfBits cycTable2Bits)
      (cycSet 13 ({2, 4, 7} : Finset (ZMod 13))) :=
  isMonotoneContagiousTriangle_of_check cycTable2Bits 2 4 7
    [(9, 2, 4, 7), (10, 9, 2, 4), (8, 4, 2, 10), (11, 2, 4, 9), (12, 2, 4, 10)]
    (by rw [cycTable2Bits_def, bitsOfString_def]; decide)

theorem isAuxContagiousPair_cycTable2 :
    IsAuxContagiousPair (bitIndices cycTable2Bits) 2 7 :=
  isAuxContagiousPair_of_check cycTable2Bits 2 7
    [(10, 7, 2, 2), (4, 10, 7, 7), (8, 4, 2, 10), (9, 2, 7, 4), (11, 2, 4, 9), (12, 2, 7, 7)]
    (by rw [cycTable2Bits_def, bitsOfString_def]; decide)

theorem cycTable2_repeat_package (k : ℕ) :
    IsAllEven (cycSetOfBits (repeatBits (4 * k + 1) cycTable2Bits)) ∧
      HasMonotoneContagiousTriangle (cycSetOfBits (repeatBits (4 * k + 1) cycTable2Bits)) ∧
      IsHeightRigid (cycSetOfBits (repeatBits (4 * k + 1) cycTable2Bits)) :=
  cycSetOfBits_repeat_four_mul_add_one_package cycTable2Bits isAllEven_cycTable2
    (hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_cycTable2⟩)
    isAuxContagiousPair_cycTable2 k

/-! #### `0010111011101` ($n = 13$, size $8$, $M = \{2,4,6\}$, $\mathrm{Aux.} = \{2,4\}$) -/

/-- Cyclotomic binary word `0010111011101` ($n = 13$, size $8$). -/
def cycTable3Bits : Fin 13 → Bool := bitsOfString 13 "0010111011101"

theorem cycTable3Bits_def : cycTable3Bits = bitsOfString 13 "0010111011101" := by rfl

theorem isAllEven_cycTable3 : IsAllEven (cycSetOfBits cycTable3Bits) :=
  isAllEven_cycSetOfBits_of_check (by omega) cycTable3Bits
    (by rw [cycTable3Bits_def, bitsOfString_def]; decide)

theorem isMonotoneContagiousTriangle_cycTable3 :
    IsMonotoneContagiousTriangle (cycSetOfBits cycTable3Bits)
      (cycSet 13 ({2, 4, 6} : Finset (ZMod 13))) :=
  isMonotoneContagiousTriangle_of_check cycTable3Bits 2 4 6
    [(8, 2, 4, 6), (10, 2, 4, 8), (9, 10, 2, 4), (5, 6, 2, 9), (12, 2, 4, 10)]
    (by rw [cycTable3Bits_def, bitsOfString_def]; decide)

theorem isAuxContagiousPair_cycTable3 :
    IsAuxContagiousPair (bitIndices cycTable3Bits) 2 4 :=
  isAuxContagiousPair_of_check cycTable3Bits 2 4
    [(6, 2, 4, 4), (8, 2, 4, 6), (9, 8, 2, 2), (5, 6, 2, 9), (10, 2, 4, 8), (12, 2, 4, 10)]
    (by rw [cycTable3Bits_def, bitsOfString_def]; decide)

theorem cycTable3_repeat_package (k : ℕ) :
    IsAllEven (cycSetOfBits (repeatBits (4 * k + 1) cycTable3Bits)) ∧
      HasMonotoneContagiousTriangle (cycSetOfBits (repeatBits (4 * k + 1) cycTable3Bits)) ∧
      IsHeightRigid (cycSetOfBits (repeatBits (4 * k + 1) cycTable3Bits)) :=
  cycSetOfBits_repeat_four_mul_add_one_package cycTable3Bits isAllEven_cycTable3
    (hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_cycTable3⟩)
    isAuxContagiousPair_cycTable3 k

/-! #### `00001101111011` ($n = 14$, size $8$, $M = \{4,5,7\}$, $\mathrm{Aux.} = \{4,7\}$) -/

/-- Cyclotomic binary word `00001101111011` ($n = 14$, size $8$). -/
def cycTable4Bits : Fin 14 → Bool := bitsOfString 14 "00001101111011"

theorem cycTable4Bits_def : cycTable4Bits = bitsOfString 14 "00001101111011" := by rfl

theorem isAllEven_cycTable4 : IsAllEven (cycSetOfBits cycTable4Bits) :=
  isAllEven_cycSetOfBits_of_check (by omega) cycTable4Bits
    (by rw [cycTable4Bits_def, bitsOfString_def]; decide)

theorem isMonotoneContagiousTriangle_cycTable4 :
    IsMonotoneContagiousTriangle (cycSetOfBits cycTable4Bits)
      (cycSet 14 ({4, 5, 7} : Finset (ZMod 14))) :=
  isMonotoneContagiousTriangle_of_check cycTable4Bits 4 5 7
    [(8, 4, 5, 7), (9, 4, 5, 8), (10, 4, 5, 9), (12, 4, 7, 9), (13, 4, 5, 12)]
    (by rw [cycTable4Bits_def, bitsOfString_def]; decide)

theorem isAuxContagiousPair_cycTable4 :
    IsAuxContagiousPair (bitIndices cycTable4Bits) 4 7 :=
  isAuxContagiousPair_of_check cycTable4Bits 4 7
    [(10, 4, 7, 7), (12, 10, 4, 4), (5, 12, 7, 10), (8, 4, 7, 5), (9, 4, 5, 8), (13, 4, 7, 10)]
    (by rw [cycTable4Bits_def, bitsOfString_def]; decide)

theorem cycTable4_repeat_package (k : ℕ) :
    IsAllEven (cycSetOfBits (repeatBits (4 * k + 1) cycTable4Bits)) ∧
      HasMonotoneContagiousTriangle (cycSetOfBits (repeatBits (4 * k + 1) cycTable4Bits)) ∧
      IsHeightRigid (cycSetOfBits (repeatBits (4 * k + 1) cycTable4Bits)) :=
  cycSetOfBits_repeat_four_mul_add_one_package cycTable4Bits isAllEven_cycTable4
    (hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_cycTable4⟩)
    isAuxContagiousPair_cycTable4 k

/-! #### `0101011111011111` ($n = 16$, size $12$, $M = \{1,3,6\}$, $\mathrm{Aux.} = \{1,6\}$) -/

/-- Cyclotomic binary word `0101011111011111` ($n = 16$, size $12$). -/
def cycTable5Bits : Fin 16 → Bool := bitsOfString 16 "0101011111011111"

theorem cycTable5Bits_def : cycTable5Bits = bitsOfString 16 "0101011111011111" := by rfl

theorem isAllEven_cycTable5 : IsAllEven (cycSetOfBits cycTable5Bits) :=
  isAllEven_cycSetOfBits_of_check (by omega) cycTable5Bits
    (by rw [cycTable5Bits_def, bitsOfString_def]; decide)

theorem isMonotoneContagiousTriangle_cycTable5 :
    IsMonotoneContagiousTriangle (cycSetOfBits cycTable5Bits)
      (cycSet 16 ({1, 3, 6} : Finset (ZMod 16))) :=
  isMonotoneContagiousTriangle_of_check cycTable5Bits 1 3 6
    [(8, 1, 3, 6), (5, 6, 3, 8), (7, 1, 3, 5), (9, 1, 3, 7), (11, 1, 3, 9),
     (12, 1, 6, 7), (13, 1, 3, 11), (14, 1, 3, 12), (15, 1, 3, 13)]
    (by rw [cycTable5Bits_def, bitsOfString_def]; decide)

theorem isAuxContagiousPair_cycTable5 :
    IsAuxContagiousPair (bitIndices cycTable5Bits) 1 6 :=
  isAuxContagiousPair_of_check cycTable5Bits 1 6
    [(11, 1, 6, 6), (5, 1, 11, 11), (7, 11, 1, 1), (3, 11, 7, 7), (8, 1, 6, 3),
     (9, 1, 5, 5), (12, 1, 6, 7), (13, 1, 6, 8), (14, 1, 6, 9), (15, 1, 11, 5)]
    (by rw [cycTable5Bits_def, bitsOfString_def]; decide)

theorem cycTable5_repeat_package (k : ℕ) :
    IsAllEven (cycSetOfBits (repeatBits (4 * k + 1) cycTable5Bits)) ∧
      HasMonotoneContagiousTriangle (cycSetOfBits (repeatBits (4 * k + 1) cycTable5Bits)) ∧
      IsHeightRigid (cycSetOfBits (repeatBits (4 * k + 1) cycTable5Bits)) :=
  cycSetOfBits_repeat_four_mul_add_one_package cycTable5Bits isAllEven_cycTable5
    (hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_cycTable5⟩)
    isAuxContagiousPair_cycTable5 k

/-! #### `000001001010010000011101010111` ($n = 30$, size $12$, $M = \{5,13,20\}$) -/

/-- Cyclotomic binary word `000001001010010000011101010111` ($n = 30$, size $12$). -/
def cycTable6Bits : Fin 30 → Bool := bitsOfString 30 "000001001010010000011101010111"

theorem cycTable6Bits_def :
    cycTable6Bits = bitsOfString 30 "000001001010010000011101010111" := by rfl

theorem isAllEven_cycTable6 : IsAllEven (cycSetOfBits cycTable6Bits) :=
  isAllEven_cycSetOfBits_of_check (by omega) cycTable6Bits
    (by rw [cycTable6Bits_def, bitsOfString_def]; decide)

theorem isMonotoneContagiousTriangle_cycTable6 :
    IsMonotoneContagiousTriangle (cycSetOfBits cycTable6Bits)
      (cycSet 30 ({5, 13, 20} : Finset (ZMod 30))) :=
  isMonotoneContagiousTriangle_of_check cycTable6Bits 5 13 20
    [(28, 5, 13, 20), (21, 20, 13, 28), (27, 28, 5, 20), (19, 13, 5, 27), (25, 21, 27, 19),
     (8, 25, 5, 28), (10, 5, 20, 25), (23, 5, 20, 8), (29, 5, 13, 21)]
    (by rw [cycTable6Bits_def, bitsOfString_def]; decide)

theorem isAuxContagiousPair_cycTable6 :
    IsAuxContagiousPair (bitIndices cycTable6Bits) 5 28 :=
  isAuxContagiousPair_of_check cycTable6Bits 5 28
    [(21, 5, 28, 28), (19, 21, 5, 5), (10, 28, 19, 19), (8, 21, 19, 10), (13, 5, 10, 8),
     (20, 28, 5, 13), (23, 5, 8, 20), (25, 5, 10, 20), (27, 5, 19, 13), (29, 5, 21, 13)]
    (by rw [cycTable6Bits_def, bitsOfString_def]; decide)

theorem cycTable6_repeat_package (k : ℕ) :
    IsAllEven (cycSetOfBits (repeatBits (4 * k + 1) cycTable6Bits)) ∧
      HasMonotoneContagiousTriangle (cycSetOfBits (repeatBits (4 * k + 1) cycTable6Bits)) ∧
      IsHeightRigid (cycSetOfBits (repeatBits (4 * k + 1) cycTable6Bits)) :=
  cycSetOfBits_repeat_four_mul_add_one_package cycTable6Bits isAllEven_cycTable6
    (hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_cycTable6⟩)
    isAuxContagiousPair_cycTable6 k

/-! #### `000100010001110100100010010111` ($n = 30$, size $12$, $M = \{3,7,18\}$) -/

/-- Cyclotomic binary word `000100010001110100100010010111` ($n = 30$, size $12$). -/
def cycTable7Bits : Fin 30 → Bool := bitsOfString 30 "000100010001110100100010010111"

theorem cycTable7Bits_def :
    cycTable7Bits = bitsOfString 30 "000100010001110100100010010111" := by rfl

theorem isAllEven_cycTable7 : IsAllEven (cycSetOfBits cycTable7Bits) :=
  isAllEven_cycSetOfBits_of_check (by omega) cycTable7Bits
    (by rw [cycTable7Bits_def, bitsOfString_def]; decide)

theorem isMonotoneContagiousTriangle_cycTable7 :
    IsMonotoneContagiousTriangle (cycSetOfBits cycTable7Bits)
      (cycSet 30 ({3, 7, 18} : Finset (ZMod 30))) :=
  isMonotoneContagiousTriangle_of_check cycTable7Bits 3 7 18
    [(22, 3, 7, 18), (11, 18, 7, 22), (15, 3, 7, 11), (25, 15, 3, 7), (12, 25, 22, 15),
     (13, 15, 3, 25), (27, 3, 18, 12), (28, 3, 18, 13), (29, 3, 7, 25)]
    (by rw [cycTable7Bits_def, bitsOfString_def]; decide)

theorem isAuxContagiousPair_cycTable7 :
    IsAuxContagiousPair (bitIndices cycTable7Bits) 3 22 :=
  isAuxContagiousPair_of_check cycTable7Bits 3 22
    [(11, 3, 22, 22), (25, 11, 3, 3), (27, 25, 11, 11), (13, 11, 27, 27), (7, 3, 27, 13),
     (12, 22, 27, 7), (15, 3, 11, 7), (18, 22, 3, 7), (28, 3, 13, 18), (29, 3, 25, 7)]
    (by rw [cycTable7Bits_def, bitsOfString_def]; decide)

theorem cycTable7_repeat_package (k : ℕ) :
    IsAllEven (cycSetOfBits (repeatBits (4 * k + 1) cycTable7Bits)) ∧
      HasMonotoneContagiousTriangle (cycSetOfBits (repeatBits (4 * k + 1) cycTable7Bits)) ∧
      IsHeightRigid (cycSetOfBits (repeatBits (4 * k + 1) cycTable7Bits)) :=
  cycSetOfBits_repeat_four_mul_add_one_package cycTable7Bits isAllEven_cycTable7
    (hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_cycTable7⟩)
    isAuxContagiousPair_cycTable7 k

/-! #### `0000100100111011011110001010111` ($n = 31$, size $16$, $M = \{4,7,11\}$) -/

/-- Cyclotomic binary word `0000100100111011011110001010111` ($n = 31$, size $16$). -/
def cycTable8Bits : Fin 31 → Bool := bitsOfString 31 "0000100100111011011110001010111"

theorem cycTable8Bits_def :
    cycTable8Bits = bitsOfString 31 "0000100100111011011110001010111" := by rfl

theorem isAllEven_cycTable8 : IsAllEven (cycSetOfBits cycTable8Bits) :=
  isAllEven_cycSetOfBits_of_check (by omega) cycTable8Bits
    (by rw [cycTable8Bits_def, bitsOfString_def]; decide)

theorem isMonotoneContagiousTriangle_cycTable8 :
    IsMonotoneContagiousTriangle (cycSetOfBits cycTable8Bits)
      (cycSet 31 ({4, 7, 11} : Finset (ZMod 31))) :=
  isMonotoneContagiousTriangle_of_check cycTable8Bits 4 7 11
    [(14, 4, 7, 11), (10, 11, 7, 14), (15, 10, 11, 14), (12, 7, 4, 15), (17, 4, 7, 14),
     (18, 4, 7, 15), (19, 4, 11, 12), (20, 4, 7, 17), (24, 4, 11, 17), (26, 4, 11, 19),
     (28, 4, 14, 18), (29, 4, 7, 26), (30, 4, 14, 20)]
    (by rw [cycTable8Bits_def, bitsOfString_def]; decide)

theorem isAuxContagiousPair_cycTable8 :
    IsAuxContagiousPair (bitIndices cycTable8Bits) 4 7 :=
  isAuxContagiousPair_of_check cycTable8Bits 4 7
    [(10, 4, 7, 7), (29, 10, 4, 4), (17, 10, 29, 29), (11, 4, 29, 17), (12, 10, 11, 11),
     (14, 4, 7, 11), (15, 4, 7, 12), (18, 4, 7, 15), (19, 4, 11, 12), (20, 4, 7, 17),
     (24, 4, 10, 18), (26, 4, 10, 20), (28, 4, 17, 15), (30, 4, 10, 24)]
    (by rw [cycTable8Bits_def, bitsOfString_def]; decide)

theorem cycTable8_repeat_package (k : ℕ) :
    IsAllEven (cycSetOfBits (repeatBits (4 * k + 1) cycTable8Bits)) ∧
      HasMonotoneContagiousTriangle (cycSetOfBits (repeatBits (4 * k + 1) cycTable8Bits)) ∧
      IsHeightRigid (cycSetOfBits (repeatBits (4 * k + 1) cycTable8Bits)) :=
  cycSetOfBits_repeat_four_mul_add_one_package cycTable8Bits isAllEven_cycTable8
    (hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_cycTable8⟩)
    isAuxContagiousPair_cycTable8 k

/-! #### `000100101110001001011100010110111` ($n = 33$, size $16$, $M = \{3,6,10\}$) -/

/-- Cyclotomic binary word `000100101110001001011100010110111` ($n = 33$, size $16$). -/
def cycTable9Bits : Fin 33 → Bool := bitsOfString 33 "000100101110001001011100010110111"

theorem cycTable9Bits_def :
    cycTable9Bits = bitsOfString 33 "000100101110001001011100010110111" := by rfl

theorem isAllEven_cycTable9 : IsAllEven (cycSetOfBits cycTable9Bits) :=
  isAllEven_cycSetOfBits_of_check (by omega) cycTable9Bits
    (by rw [cycTable9Bits_def, bitsOfString_def]; decide)

theorem isMonotoneContagiousTriangle_cycTable9 :
    IsMonotoneContagiousTriangle (cycSetOfBits cycTable9Bits)
      (cycSet 33 ({3, 6, 10} : Finset (ZMod 33))) :=
  isMonotoneContagiousTriangle_of_check cycTable9Bits 3 6 10
    [(32, 10, 3, 6), (14, 32, 3, 10), (17, 3, 6, 14), (9, 14, 6, 17), (8, 9, 3, 14),
     (19, 3, 14, 8), (20, 3, 6, 17), (21, 3, 10, 14), (25, 3, 9, 19), (27, 3, 10, 20),
     (28, 3, 6, 25), (30, 3, 6, 27), (31, 3, 6, 28)]
    (by rw [cycTable9Bits_def, bitsOfString_def]; decide)

theorem isAuxContagiousPair_cycTable9 :
    IsAuxContagiousPair (bitIndices cycTable9Bits) 3 8 :=
  isAuxContagiousPair_of_check cycTable9Bits 3 8
    [(31, 8, 3, 3), (21, 8, 31, 31), (6, 3, 21, 21), (9, 3, 6, 6), (10, 8, 9, 9),
     (14, 3, 8, 9), (17, 3, 6, 14), (19, 3, 8, 14), (20, 3, 6, 17), (25, 3, 8, 20),
     (27, 3, 21, 9), (28, 3, 21, 10), (30, 3, 8, 25), (32, 3, 8, 27)]
    (by rw [cycTable9Bits_def, bitsOfString_def]; decide)

theorem cycTable9_repeat_package (k : ℕ) :
    IsAllEven (cycSetOfBits (repeatBits (4 * k + 1) cycTable9Bits)) ∧
      HasMonotoneContagiousTriangle (cycSetOfBits (repeatBits (4 * k + 1) cycTable9Bits)) ∧
      IsHeightRigid (cycSetOfBits (repeatBits (4 * k + 1) cycTable9Bits)) :=
  cycSetOfBits_repeat_four_mul_add_one_package cycTable9Bits isAllEven_cycTable9
    (hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_cycTable9⟩)
    isAuxContagiousPair_cycTable9 k

/-! #### `00000010101001011101011001000101111` ($n = 35$, size $16$, $M = \{6,8,13\}$) -/

/-- Cyclotomic binary word `00000010101001011101011001000101111` ($n = 35$, size $16$). -/
def cycTable10Bits : Fin 35 → Bool := bitsOfString 35 "00000010101001011101011001000101111"

theorem cycTable10Bits_def :
    cycTable10Bits = bitsOfString 35 "00000010101001011101011001000101111" := by rfl

theorem isAllEven_cycTable10 : IsAllEven (cycSetOfBits cycTable10Bits) :=
  isAllEven_cycSetOfBits_of_check (by omega) cycTable10Bits
    (by rw [cycTable10Bits_def, bitsOfString_def]; decide)

theorem isMonotoneContagiousTriangle_cycTable10 :
    IsMonotoneContagiousTriangle (cycSetOfBits cycTable10Bits)
      (cycSet 35 ({6, 8, 13} : Finset (ZMod 35))) :=
  isMonotoneContagiousTriangle_of_check cycTable10Bits 6 8 13
    [(15, 6, 8, 13), (10, 13, 8, 15), (17, 6, 8, 15), (19, 6, 8, 17), (16, 13, 10, 19),
     (21, 6, 8, 19), (22, 6, 13, 15), (25, 6, 15, 16), (29, 6, 13, 22), (31, 6, 8, 29),
     (32, 6, 13, 25), (33, 6, 8, 31), (34, 6, 8, 32)]
    (by rw [cycTable10Bits_def, bitsOfString_def]; decide)

theorem isAuxContagiousPair_cycTable10 :
    IsAuxContagiousPair (bitIndices cycTable10Bits) 6 15 :=
  isAuxContagiousPair_of_check cycTable10Bits 6 15
    [(32, 15, 6, 6), (33, 32, 15, 15), (16, 15, 33, 33), (8, 6, 33, 16), (10, 6, 8, 8),
     (13, 16, 32, 32), (17, 6, 15, 8), (19, 6, 15, 10), (21, 6, 8, 19), (22, 6, 15, 13),
     (25, 6, 15, 16), (29, 6, 16, 19), (31, 6, 15, 22), (34, 6, 15, 25)]
    (by rw [cycTable10Bits_def, bitsOfString_def]; decide)

theorem cycTable10_repeat_package (k : ℕ) :
    IsAllEven (cycSetOfBits (repeatBits (4 * k + 1) cycTable10Bits)) ∧
      HasMonotoneContagiousTriangle (cycSetOfBits (repeatBits (4 * k + 1) cycTable10Bits)) ∧
      IsHeightRigid (cycSetOfBits (repeatBits (4 * k + 1) cycTable10Bits)) :=
  cycSetOfBits_repeat_four_mul_add_one_package cycTable10Bits isAllEven_cycTable10
    (hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_cycTable10⟩)
    isAuxContagiousPair_cycTable10 k

/-! #### `00000011000010010011100011101011111` ($n = 35$, size $16$, $M = \{6,7,15\}$) -/

/-- Cyclotomic binary word `00000011000010010011100011101011111` ($n = 35$, size $16$). -/
def cycTable11Bits : Fin 35 → Bool := bitsOfString 35 "00000011000010010011100011101011111"

theorem cycTable11Bits_def :
    cycTable11Bits = bitsOfString 35 "00000011000010010011100011101011111" := by rfl

theorem isAllEven_cycTable11 : IsAllEven (cycSetOfBits cycTable11Bits) :=
  isAllEven_cycSetOfBits_of_check (by omega) cycTable11Bits
    (by rw [cycTable11Bits_def, bitsOfString_def]; decide)

theorem isMonotoneContagiousTriangle_cycTable11 :
    IsMonotoneContagiousTriangle (cycSetOfBits cycTable11Bits)
      (cycSet 35 ({6, 7, 15} : Finset (ZMod 35))) :=
  isMonotoneContagiousTriangle_of_check cycTable11Bits 6 7 15
    [(33, 15, 6, 7), (24, 15, 6, 33), (25, 6, 7, 24), (26, 6, 7, 25), (18, 6, 33, 26),
     (12, 18, 6, 24), (19, 6, 7, 18), (20, 6, 7, 19), (28, 6, 15, 19), (30, 6, 24, 12),
     (31, 6, 7, 30), (32, 6, 7, 31), (34, 6, 7, 33)]
    (by rw [cycTable11Bits_def, bitsOfString_def]; decide)

theorem isAuxContagiousPair_cycTable11 :
    IsAuxContagiousPair (bitIndices cycTable11Bits) 6 12 :=
  isAuxContagiousPair_of_check cycTable11Bits 6 12
    [(18, 6, 12, 12), (24, 6, 12, 18), (7, 6, 24, 24), (19, 6, 18, 7), (20, 6, 7, 19),
     (15, 12, 7, 20), (25, 6, 12, 19), (26, 6, 12, 20), (28, 6, 19, 15), (30, 6, 12, 24),
     (31, 6, 12, 25), (32, 6, 12, 26), (33, 6, 24, 15), (34, 6, 12, 28)]
    (by rw [cycTable11Bits_def, bitsOfString_def]; decide)

theorem cycTable11_repeat_package (k : ℕ) :
    IsAllEven (cycSetOfBits (repeatBits (4 * k + 1) cycTable11Bits)) ∧
      HasMonotoneContagiousTriangle (cycSetOfBits (repeatBits (4 * k + 1) cycTable11Bits)) ∧
      IsHeightRigid (cycSetOfBits (repeatBits (4 * k + 1) cycTable11Bits)) :=
  cycSetOfBits_repeat_four_mul_add_one_package cycTable11Bits isAllEven_cycTable11
    (hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_cycTable11⟩)
    isAuxContagiousPair_cycTable11 k

/-! #### `00010001010010011000100100110111111` ($n = 35$, size $16$, $M = \{3,7,12\}$) -/

/-- Cyclotomic binary word `00010001010010011000100100110111111` ($n = 35$, size $16$). -/
def cycTable12Bits : Fin 35 → Bool := bitsOfString 35 "00010001010010011000100100110111111"

theorem cycTable12Bits_def :
    cycTable12Bits = bitsOfString 35 "00010001010010011000100100110111111" := by rfl

theorem isAllEven_cycTable12 : IsAllEven (cycSetOfBits cycTable12Bits) :=
  isAllEven_cycSetOfBits_of_check (by omega) cycTable12Bits
    (by rw [cycTable12Bits_def, bitsOfString_def]; decide)

theorem isMonotoneContagiousTriangle_cycTable12 :
    IsMonotoneContagiousTriangle (cycSetOfBits cycTable12Bits)
      (cycSet 35 ({3, 7, 12} : Finset (ZMod 35))) :=
  isMonotoneContagiousTriangle_of_check cycTable12Bits 3 7 12
    [(16, 3, 7, 12), (20, 3, 7, 16), (15, 12, 7, 20), (23, 12, 20, 15), (9, 23, 12, 20),
     (26, 3, 20, 9), (27, 3, 7, 23), (29, 3, 12, 20), (30, 3, 7, 26), (31, 3, 7, 27),
     (32, 3, 12, 23), (33, 3, 7, 29), (34, 3, 7, 30)]
    (by rw [cycTable12Bits_def, bitsOfString_def]; decide)

theorem isAuxContagiousPair_cycTable12 :
    IsAuxContagiousPair (bitIndices cycTable12Bits) 3 7 :=
  isAuxContagiousPair_of_check cycTable12Bits 3 7
    [(34, 7, 3, 3), (15, 34, 7, 7), (23, 7, 15, 15), (12, 34, 23, 23), (9, 15, 12, 12),
     (16, 3, 7, 12), (20, 3, 7, 16), (26, 3, 9, 20), (27, 3, 7, 23), (29, 3, 23, 9),
     (30, 3, 7, 26), (31, 3, 7, 27), (32, 3, 15, 20), (33, 3, 7, 29)]
    (by rw [cycTable12Bits_def, bitsOfString_def]; decide)

theorem cycTable12_repeat_package (k : ℕ) :
    IsAllEven (cycSetOfBits (repeatBits (4 * k + 1) cycTable12Bits)) ∧
      HasMonotoneContagiousTriangle (cycSetOfBits (repeatBits (4 * k + 1) cycTable12Bits)) ∧
      IsHeightRigid (cycSetOfBits (repeatBits (4 * k + 1) cycTable12Bits)) :=
  cycSetOfBits_repeat_four_mul_add_one_package cycTable12Bits isAllEven_cycTable12
    (hasMonotoneContagiousTriangle_iff.mpr ⟨_, isMonotoneContagiousTriangle_cycTable12⟩)
    isAuxContagiousPair_cycTable12 k

end Table1Sets

end Papers.arxiv_2610_38864
