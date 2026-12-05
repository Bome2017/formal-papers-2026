module

public import Papers.arxiv_2602_08778.PartitionTheorem
public import Papers.arxiv_2602_08778.RegularAndSparsity

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Le Houérou, Ludovic Patey,
   "Partition theorems for Ketonen-Solovay largeness: Hardy-like version", arXiv:2602.08778
   (v2), https://arxiv.org/abs/2602.08778. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Regular Deconstruction and Sparsity Extraction (`arxiv-2602.08778`)

Formalization under standard Lean axioms of the regular deconstruction proposition
(`prop:regular-deconstruction`), generalized deconstruction corollary
(`cor:regular-deconstruction-improved`), and sparsity extraction lemma
(`lem:sparsity-simplified`) from Subsections 3.1 and 3.2 of
Quentin Le Houérou and Ludovic Patey, *Partition theorems for Ketonen–Solovay largeness:
Hardy-like version* (`arXiv:2602.08778v2`).
-/

@[expose] public section

namespace Papers.arxiv_2602_08778

universe u

/-! ### 1. Ordinal Arithmetic Helpers for $\omega^n \cdot k$ -/

section OrdinalHelpers

/-- Every $\omega^n \cdot k$-large set with `1 ≤ k` is nonempty. -/
theorem isKSLarge_omega0_opow_mul_nonempty {n k : ℕ} (hk : 1 ≤ k) {X : Finset ℕ}
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast k : Ordinal.{u})) X) :
    X.Nonempty := by
  obtain ⟨B, hB_sub, _, hB_large⟩ := Finset.isKSLarge_omega0_opow_mul_iff.mp hX
  let i₀ : Fin k := ⟨0, hk⟩
  obtain ⟨x, hx⟩ := isKSLarge_omega0_opow_nonempty (hB_large i₀)
  exact ⟨x, hB_sub i₀ hx⟩

private lemma omega0_opow_mul_natCast_lt_epsilon0 (n k : ℕ) :
    (Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast k : Ordinal.{u}) <
      Ordinal.epsilon.{u} 0 := by
  have hn : (n : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    (Ordinal.natCast_lt_omega0 n).trans (Ordinal.omega0_lt_epsilon 0)
  have h1 : (Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.omega0_opow_lt_epsilon0 hn
  induction k with
  | zero => simp [Ordinal.epsilon_pos 0]
  | succ k ih =>
    rw [Nat.cast_succ, mul_add_one]
    exact Ordinal.add_lt_epsilon0 ih h1

private lemma cnfSeparated_omega0_opow_mul_omega0_opow {a b k : ℕ} (hba : b ≤ a) (hk : 1 ≤ k) :
    Ordinal.CNFSeparated
      ((Ordinal.omega0.{u}) ^ (a : Ordinal.{u}) * (Nat.cast k : Ordinal.{u}))
      ((Ordinal.omega0.{u}) ^ (b : Ordinal.{u})) := by
  refine Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦ ?_)
  rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ (by omega : k ≠ 0),
    Finset.mem_singleton] at he₁
  have h2 : (Ordinal.omega0.{u}) ^ (b : Ordinal.{u}) =
      (Ordinal.omega0.{u}) ^ (b : Ordinal.{u}) * (Nat.cast 1 : Ordinal.{u}) := by simp
  rw [h2, Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ Nat.one_ne_zero,
    Finset.mem_singleton] at he₂
  subst he₁; subst he₂
  exact Nat.cast_le.mpr hba

private lemma isKSLarge_omega0_opow_add_of_strictBlockLT {a b : ℕ} (hba : b ≤ a)
    {A B : Finset ℕ} (hblk : Finset.StrictBlockLT A B)
    (hA : Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (b : Ordinal.{u})) A)
    (hB : Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (a : Ordinal.{u})) B) :
    Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ (a : Ordinal.{u}) + (Ordinal.omega0.{u}) ^ (b : Ordinal.{u}))
      (A ∪ B) := by
  have ha : (Ordinal.omega0.{u}) ^ (a : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.omega0_opow_lt_epsilon0
      ((Ordinal.natCast_lt_omega0 a).trans (Ordinal.omega0_lt_epsilon 0))
  have hb : (Ordinal.omega0.{u}) ^ (b : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.omega0_opow_lt_epsilon0
      ((Ordinal.natCast_lt_omega0 b).trans (Ordinal.omega0_lt_epsilon 0))
  have hsep : Ordinal.CNFSeparated ((Ordinal.omega0.{u}) ^ (a : Ordinal.{u}))
      ((Ordinal.omega0.{u}) ^ (b : Ordinal.{u})) := by
    simpa using cnfSeparated_omega0_opow_mul_omega0_opow hba (by omega : 1 ≤ 1)
  exact (Finset.isKSLarge_add_iff_of_cnfSeparated ha hb hsep).mpr
    ⟨A, B, Finset.subset_union_left, Finset.subset_union_right, hblk, hA, hB⟩

private lemma split_omega0_opow_succ_add_omega0_opow {n m : ℕ} {X : Finset ℕ}
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ ((n + (m + 1) : ℕ) : Ordinal.{u}) +
        (Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) X) :
    ∃ A B : Finset ℕ, A ⊆ X ∧ B ⊆ X ∧ Finset.StrictBlockLT A B ∧
      Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) A ∧
      Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ ((n + (m + 1) : ℕ) : Ordinal.{u})) B := by
  have ha : (Ordinal.omega0.{u}) ^ ((n + (m + 1) : ℕ) : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.omega0_opow_lt_epsilon0
      ((Ordinal.natCast_lt_omega0 (n + (m + 1))).trans (Ordinal.omega0_lt_epsilon 0))
  have hb : (Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.omega0_opow_lt_epsilon0
      ((Ordinal.natCast_lt_omega0 n).trans (Ordinal.omega0_lt_epsilon 0))
  by_cases hpos : ∀ x ∈ X, 0 < x
  · have hsep : Ordinal.CNFSeparated
        ((Ordinal.omega0.{u}) ^ ((n + (m + 1) : ℕ) : Ordinal.{u}))
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) := by
      simpa using cnfSeparated_omega0_opow_mul_omega0_opow (by omega : n ≤ n + (m + 1))
        (by omega : 1 ≤ 1)
    have hX' : Finset.IsKSLarge
        (Ordinal.nadd ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}))
          ((Ordinal.omega0.{u}) ^ ((n + (m + 1) : ℕ) : Ordinal.{u}))) X := by
      rw [Ordinal.nadd_comm, ← Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep]
      exact hX
    exact splitting_property hb ha hpos hX'
  · push Not at hpos
    obtain ⟨z, hzX, hz0⟩ := hpos
    have h0X : 0 ∈ X := Nat.eq_zero_of_le_zero hz0 ▸ hzX
    refine ⟨{0}, X.erase 0, Finset.singleton_subset_iff.mpr h0X,
      Finset.erase_subset 0 X, ?_, ?_, ?_⟩
    · intro x hx y hy
      rw [Finset.mem_singleton] at hx
      subst hx
      exact Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hy)
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Nat.cast_zero, Ordinal.opow_zero, ← Nat.cast_one, Finset.isKSLarge_natCast_iff]
        simp
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        exact isKSLarge_omega0_opow_succ_singleton_zero r
    · have hsep : Ordinal.CNFSeparated
          ((Ordinal.omega0.{u}) ^ ((n + (m + 1) : ℕ) : Ordinal.{u}))
          ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) := by
        simpa using cnfSeparated_omega0_opow_mul_omega0_opow (by omega : n ≤ n + (m + 1))
          (by omega : 1 ≤ 1)
      have hins : insert 0 (X.erase 0) = X := Finset.insert_erase h0X
      have hX_ins := hX
      rw [← hins, Finset.isKSLarge_iff,
        Finset.ksEval_insert_of_lt (fun y hy ↦ Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hy)),
        Ordinal.ksFundSeq_of_cnfSeparated ha hb hsep (Ordinal.opow_pos _ Ordinal.omega0_pos) 0]
        at hX_ins
      have hks0 : Ordinal.ksFundSeq ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) 0 = 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [Nat.cast_zero, Ordinal.opow_zero,
            show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm,
            Ordinal.ksFundSeq_add_one (Ordinal.epsilon_pos 0) 0]
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          have hr_eps : (r : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
            (Ordinal.natCast_lt_omega0 r).trans (Ordinal.omega0_lt_epsilon 0)
          rw [Nat.cast_succ, Ordinal.ksFundSeq_opow_succ hr_eps 0, Nat.cast_zero, mul_zero]
      rw [hks0, add_zero] at hX_ins
      exact hX_ins

end OrdinalHelpers

/-! ### 2. Regular Deconstruction (`prop:regular-deconstruction`) -/

section RegularDeconstruction

/-- **Regular deconstruction proposition** (`prop:regular-deconstruction`):
For every $n, m \in \mathbb{N}$ and every $\omega^{n+m} + \omega^n$-large set $X$, there exist
$d \in \mathbb{N}$, strictly ordered $\omega^n$-large subsets $B_0 < \dots < B_{d-1}$ of $X$,
and an extra $\omega^n$-large subset $B_{\mathrm{last}} \subseteq X$ strictly above all $B_i$
such that $\{\max B_i : i < d\}$ is $\omega^m$-large. -/
theorem regular_deconstruction {n m : ℕ} {X : Finset ℕ}
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ ((n + m : ℕ) : Ordinal.{u}) +
        (Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) X) :
    ∃ (d : ℕ) (B : Fin d → Finset ℕ) (B_last : Finset ℕ),
      (∀ i, B i ⊆ X) ∧
      B_last ⊆ X ∧
      (∀ i j, i < j → Finset.StrictBlockLT (B i) (B j)) ∧
      (∀ i, Finset.StrictBlockLT (B i) B_last) ∧
      (∃ hB : ∀ i, Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) (B i),
        Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) B_last ∧
        Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}))
          (Finset.univ.image fun i ↦
            (B i).max' (isKSLarge_omega0_opow_nonempty (hB i)))) := by
  induction m generalizing X with
  | zero =>
    have hmul : Finset.IsKSLarge
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast 2 : Ordinal.{u})) X := by
      have h2 : (Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast 2 : Ordinal.{u}) =
          (Ordinal.omega0.{u}) ^ ((n + 0 : ℕ) : Ordinal.{u}) +
            (Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) := by
        rw [Nat.add_zero, show (Nat.cast 2 : Ordinal.{u}) = 1 + 1 from by norm_num,
          mul_add_one, mul_one]
      rwa [h2]
    obtain ⟨Y, hY_sub, hY_lt, hY_large⟩ := Finset.isKSLarge_omega0_opow_mul_iff.mp hmul
    refine ⟨1, fun _ ↦ Y 0, Y 1, fun _ ↦ hY_sub 0, hY_sub 1,
      fun i j hij ↦ absurd hij (by omega),
      fun _ ↦ hY_lt 0 1 (by decide),
      ⟨fun _ ↦ hY_large 0, hY_large 1, ?_⟩⟩
    rw [Nat.cast_zero, Finset.isKSLarge_omega0_opow_zero_iff]
    exact ⟨(Y 0).max' (isKSLarge_omega0_opow_nonempty (hY_large 0)),
      Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 1))⟩
  | succ m ih =>
    obtain ⟨A, C, hAX, hCX, hAC, hA_large, hC_large⟩ :=
      split_omega0_opow_succ_add_omega0_opow hX
    rw [Nat.cast_add, Nat.cast_succ, ← add_assoc, ← Nat.cast_add] at hC_large
    rw [Finset.isKSLarge_omega0_opow_succ_iff] at hC_large
    obtain ⟨hCne, hC'_large⟩ := hC_large
    set k : ℕ := C.min' hCne
    have hk_pos : 1 ≤ k := by
      obtain ⟨a, ha⟩ := isKSLarge_omega0_opow_nonempty hA_large
      have hlt : a < k := hAC a ha k (Finset.min'_mem C hCne)
      omega
    obtain ⟨Z, hZ_sub, hZ_lt, hZ_large⟩ := Finset.isKSLarge_omega0_opow_mul_iff.mp hC'_large
    have h_step : ∀ r (hr : r < k),
        ∃ (L : ℕ) (W : Fin L → Finset ℕ) (W_last : Finset ℕ),
          (∀ i, W i ⊆ Finset.univ.biUnion (fun j : Fin (r + 1) ↦ Z ⟨j.1, by omega⟩)) ∧
          W_last ⊆ Finset.univ.biUnion (fun j : Fin (r + 1) ↦ Z ⟨j.1, by omega⟩) ∧
          (∀ i₁ i₂, i₁ < i₂ → Finset.StrictBlockLT (W i₁) (W i₂)) ∧
          (∀ i, Finset.StrictBlockLT (W i) W_last) ∧
          (∃ hW : ∀ i, Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) (W i),
            Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) W_last ∧
            Finset.IsKSLarge
              ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast r : Ordinal.{u}))
              (Finset.univ.image fun i ↦
                (W i).max' (isKSLarge_omega0_opow_nonempty (hW i)))) := by
      intro r
      induction r with
      | zero =>
        intro hr
        refine ⟨0, Fin.elim0, Z ⟨0, hr⟩, fun i ↦ Fin.elim0 i, ?_,
          fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
          ⟨fun i ↦ Fin.elim0 i,
            Finset.isKSLarge_omega0_opow_mono (by omega : n ≤ n + m) (hZ_large ⟨0, hr⟩), ?_⟩⟩
        · exact Finset.subset_biUnion_of_mem
            (fun j : Fin 1 ↦ Z ⟨j.1, by omega⟩) (Finset.mem_univ (0 : Fin 1))
        · simp [Finset.isKSLarge_zero]
      | succ r ihr =>
        intro hr
        obtain ⟨L, W, W_last, hW_sub, hWlast_sub, hW_lt, hW_last_lt,
          ⟨hW_large, hWlast_large, hWmax_large⟩⟩ := ihr (Nat.lt_of_succ_lt hr)
        have hWlast_lt_Z : Finset.StrictBlockLT W_last (Z ⟨r + 1, hr⟩) := by
          intro x hx y hy
          rcases Finset.mem_biUnion.mp (hWlast_sub hx) with ⟨j, _, hxj⟩
          exact hZ_lt ⟨j.1, by omega⟩ ⟨r + 1, hr⟩ (Fin.mk_lt_mk.mpr (by omega)) x hxj y hy
        have hpair_large := isKSLarge_omega0_opow_add_of_strictBlockLT
          (by omega : n ≤ n + m) hWlast_lt_Z hWlast_large (hZ_large ⟨r + 1, hr⟩)
        obtain ⟨d', U, U_last, hU_sub, hUlast_sub, hU_lt, hU_last_lt,
          ⟨hU_large, hUlast_large, hUmax_large⟩⟩ := ih hpair_large
        have hsub_union : W_last ∪ Z ⟨r + 1, hr⟩ ⊆
            Finset.univ.biUnion (fun j : Fin (r + 1 + 1) ↦ Z ⟨j.1, by omega⟩) := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxW | hxZ
          · rcases Finset.mem_biUnion.mp (hWlast_sub hxW) with ⟨j, _, hxj⟩
            exact Finset.mem_biUnion.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, hxj⟩
          · exact Finset.mem_biUnion.mpr ⟨⟨r + 1, by omega⟩, Finset.mem_univ _, hxZ⟩
        have hW_lt_pair : ∀ i, Finset.StrictBlockLT (W i) (W_last ∪ Z ⟨r + 1, hr⟩) := by
          intro i x hx y hy
          rcases Finset.mem_union.mp hy with hyW | hyZ
          · exact hW_last_lt i x hx y hyW
          · obtain ⟨w, hw⟩ := isKSLarge_omega0_opow_nonempty hWlast_large
            exact (hW_last_lt i x hx w hw).trans (hWlast_lt_Z w hw y hyZ)
        let W' : Fin (L + d') → Finset ℕ := Fin.append W U
        have hW'_large : ∀ i, Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) (W' i) :=
          Fin.addCases (fun i ↦ by simpa [W'] using hW_large i)
            (fun j ↦ by simpa [W'] using hU_large j)
        refine ⟨L + d', W', U_last, ?_, hUlast_sub.trans hsub_union, ?_, ?_,
          ⟨hW'_large, hUlast_large, ?_⟩⟩
        · refine Fin.addCases ?_ ?_
          · intro i x hx
            simp only [W', Fin.append_left] at hx
            rcases Finset.mem_biUnion.mp (hW_sub i hx) with ⟨j, _, hxj⟩
            exact Finset.mem_biUnion.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, hxj⟩
          · intro j
            simp only [W', Fin.append_right]
            exact (hU_sub j).trans hsub_union
        · intro i₁ i₂
          refine Fin.addCases ?_ ?_ i₁
          · intro a₁
            refine Fin.addCases ?_ ?_ i₂
            · intro a₂ hlt
              simp only [W', Fin.append_left]
              have h1 : (Fin.castAdd d' a₁).1 < (Fin.castAdd d' a₂).1 := hlt
              exact hW_lt a₁ a₂ (Fin.lt_def.mpr h1)
            · intro b₂ _
              simp only [W', Fin.append_left, Fin.append_right]
              exact Finset.StrictBlockLT.subset Finset.Subset.rfl (hU_sub b₂) (hW_lt_pair a₁)
          · intro b₁
            refine Fin.addCases ?_ ?_ i₂
            · intro a₂ hlt
              exfalso
              have h1 : (Fin.natAdd L b₁).1 < (Fin.castAdd d' a₂).1 := hlt
              simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
              omega
            · intro b₂ hlt
              simp only [W', Fin.append_right]
              have h1 : (Fin.natAdd L b₁).1 < (Fin.natAdd L b₂).1 := hlt
              simp only [Fin.val_natAdd] at h1
              exact hU_lt b₁ b₂ (Fin.lt_def.mpr (by omega))
        · refine Fin.addCases ?_ ?_
          · intro i
            simp only [W', Fin.append_left]
            exact Finset.StrictBlockLT.subset Finset.Subset.rfl hUlast_sub (hW_lt_pair i)
          · intro j
            simp only [W', Fin.append_right]
            exact hU_last_lt j
        · let M₀ : Finset ℕ := Finset.univ.image fun i : Fin L ↦
            (W i).max' (isKSLarge_omega0_opow_nonempty (hW_large i))
          let M₁ : Finset ℕ := Finset.univ.image fun j : Fin d' ↦
            (U j).max' (isKSLarge_omega0_opow_nonempty (hU_large j))
          have hM_eq : (Finset.univ.image fun i : Fin (L + d') ↦
              (W' i).max' (isKSLarge_omega0_opow_nonempty (hW'_large i))) = M₀ ∪ M₁ := by
            ext x
            simp only [M₀, M₁, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
            constructor
            · rintro ⟨i, rfl⟩
              refine Fin.addCases (fun a ↦ Or.inl ⟨a, ?_⟩) (fun b ↦ Or.inr ⟨b, ?_⟩) i
              · simp [W']
              · simp [W']
            · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
              · exact ⟨Fin.castAdd d' a, by simp [W']⟩
              · exact ⟨Fin.natAdd L b, by simp [W']⟩
          rw [hM_eq]
          have hM_blk : Finset.StrictBlockLT M₀ M₁ := by
            intro x hx y hy
            rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
            have hb_mem :
                (U b).max' (isKSLarge_omega0_opow_nonempty (hU_large b)) ∈
                  W_last ∪ Z ⟨r + 1, hr⟩ :=
              hU_sub b (Finset.max'_mem _ _)
            exact hW_lt_pair a _ (Finset.max'_mem _ _) _ hb_mem
          obtain ⟨Y₀, hY₀_sub, hY₀_lt, hY₀_large⟩ :=
            Finset.isKSLarge_omega0_opow_mul_iff.mp hWmax_large
          refine Finset.isKSLarge_omega0_opow_mul_iff.mpr
            ⟨Fin.snoc Y₀ M₁, ?_, ?_, ?_⟩
          · intro j
            refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · simp only [Fin.snoc_last]; exact Finset.subset_union_right
            · simp only [Fin.snoc_castSucc]; exact (hY₀_sub i).trans Finset.subset_union_left
          · intro j₁ j₂
            refine Fin.lastCases ?_ (fun a₁ ↦ ?_) j₁
            · refine Fin.lastCases ?_ (fun a₂ ↦ ?_) j₂
              · intro hlt; exact absurd hlt (lt_irrefl _)
              · intro hlt; exact absurd hlt (not_lt_of_ge (Fin.le_last _))
            · refine Fin.lastCases ?_ (fun a₂ ↦ ?_) j₂
              · intro _
                simp only [Fin.snoc_castSucc, Fin.snoc_last]
                exact Finset.StrictBlockLT.subset (hY₀_sub a₁) Finset.Subset.rfl hM_blk
              · intro hlt
                simp only [Fin.snoc_castSucc]
                exact hY₀_lt a₁ a₂ (Fin.castSucc_lt_castSucc_iff.mp hlt)
          · intro j
            refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · simp only [Fin.snoc_last]; exact hUmax_large
            · simp only [Fin.snoc_castSucc]; exact hY₀_large i
    obtain ⟨L, W, W_last, hW_sub, hWlast_sub, hW_lt, hW_last_lt,
      ⟨hW_large, hWlast_large, hWmax_large⟩⟩ := h_step (k - 1) (Nat.sub_lt hk_pos Nat.one_pos)
    have hZ_to_X : ∀ x ∈ Finset.univ.biUnion (fun j : Fin (k - 1 + 1) ↦ Z ⟨j.1, by omega⟩),
        x ∈ C.erase k := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
      exact hZ_sub ⟨j.1, by omega⟩ hxj
    have hA_lt_W : ∀ i, Finset.StrictBlockLT A (W i) := by
      intro i x hx y hy
      exact hAC x hx y (Finset.mem_of_mem_erase (hZ_to_X y (hW_sub i hy)))
    have hA_lt_Wlast : Finset.StrictBlockLT A W_last := by
      intro x hx y hy
      exact hAC x hx y (Finset.mem_of_mem_erase (hZ_to_X y (hWlast_sub hy)))
    let B : Fin (L + 1) → Finset ℕ := Fin.cons A W
    have hB_large : ∀ i, Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) (B i) :=
      Fin.cases hA_large hW_large
    refine ⟨L + 1, B, W_last, ?_,
      fun x hx ↦ hCX (Finset.mem_of_mem_erase (hZ_to_X x (hWlast_sub hx))),
      ?_, ?_, ⟨hB_large, hWlast_large, ?_⟩⟩
    · refine Fin.cases hAX fun i x hx ↦ hCX (Finset.mem_of_mem_erase (hZ_to_X x (hW_sub i hx)))
    · intro i₁ i₂
      refine Fin.cases ?_ ?_ i₁ <;> refine Fin.cases ?_ ?_ i₂
      · intro hlt; exact absurd hlt (lt_irrefl _)
      · intro j _; exact hA_lt_W j
      · intro i hlt; exact absurd hlt (not_lt_of_ge (Fin.zero_le _))
      · intro j₂ j₁ hlt; exact hW_lt j₁ j₂ (Fin.succ_lt_succ_iff.mp hlt)
    · exact Fin.cases hA_lt_Wlast hW_last_lt
    · let M : Finset ℕ := Finset.univ.image fun i : Fin (L + 1) ↦
        (B i).max' (isKSLarge_omega0_opow_nonempty (hB_large i))
      let M_tail : Finset ℕ := Finset.univ.image fun i : Fin L ↦
        (W i).max' (isKSLarge_omega0_opow_nonempty (hW_large i))
      set a₀ : ℕ := A.max' (isKSLarge_omega0_opow_nonempty hA_large)
      have ha₀_lt_tail : ∀ x ∈ M_tail, a₀ < x := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hA_lt_W i a₀ (Finset.max'_mem A _) _ (Finset.max'_mem (W i) _)
      have hM_eq : M = insert a₀ M_tail := by
        ext x
        simp only [M, M_tail, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨i, rfl⟩
          refine Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨j.succ, rfl⟩
      have hMne : M.Nonempty := by rw [hM_eq]; exact Finset.insert_nonempty _ _
      have hM_min : M.min' hMne = a₀ := by
        apply le_antisymm
        · exact Finset.min'_le _ a₀ (hM_eq ▸ Finset.mem_insert_self _ _)
        · exact (Finset.le_min'_iff _ _).mpr fun x hx ↦ by
            rw [hM_eq] at hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact le_rfl
            · exact (ha₀_lt_tail x hx').le
      have hM_erase : M.erase a₀ = M_tail := by
        rw [hM_eq]
        exact Finset.erase_insert fun hmem ↦ (ha₀_lt_tail a₀ hmem).false
      have ha₀_lt_k : a₀ < k := hAC a₀ (Finset.max'_mem A _) k (Finset.min'_mem C hCne)
      rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff]
      refine ⟨hMne, ?_⟩
      rw [hM_min]
      rw [hM_erase]
      rcases Nat.eq_zero_or_pos a₀ with ha₀0 | ha₀_pos
      · rw [ha₀0, Nat.cast_zero, mul_zero]
        exact Finset.isKSLarge_zero M_tail
      · have hm_eps : (Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
          Ordinal.omega0_opow_lt_epsilon0
            ((Ordinal.natCast_lt_omega0 m).trans (Ordinal.omega0_lt_epsilon 0))
        have htail_eps := omega0_opow_mul_natCast_lt_epsilon0.{u} m (k - 1)
        have hsep : Ordinal.CNFSeparated
            ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast a₀ : Ordinal.{u}))
            ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast (k - 1 - a₀) : Ordinal.{u})) := by
          rcases eq_or_ne (k - 1 - a₀) 0 with hdiff0 | hdiff_pos
          · simp [hdiff0, Ordinal.cnfSeparated_zero_right]
          · refine Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦ ?_)
            rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
              Finsupp.support_single _ (by omega : a₀ ≠ 0), Finset.mem_singleton] at he₁
            rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
              Finsupp.support_single _ hdiff_pos, Finset.mem_singleton] at he₂
            subst he₁; subst he₂; exact le_rfl
        have hsplit : (Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) *
            (Nat.cast (k - 1) : Ordinal.{u}) =
            Ordinal.nadd
              ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast a₀ : Ordinal.{u}))
              ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) *
                (Nat.cast (k - 1 - a₀) : Ordinal.{u})) := by
          have hk1_eq : k - 1 = a₀ + (k - 1 - a₀) := by omega
          conv_lhs => rw [hk1_eq, Nat.cast_add, mul_add]
          exact Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep
        rw [hsplit] at hWmax_large
        have hM_tail_pos : ∀ x ∈ M_tail, 0 < x := fun x hx ↦
          lt_of_le_of_lt (Nat.zero_le a₀) (ha₀_lt_tail x hx)
        obtain ⟨P₀, _, hP₀_sub, _, _, hP₀_large, _⟩ :=
          splitting_property (omega0_opow_mul_natCast_lt_epsilon0 m a₀)
            (omega0_opow_mul_natCast_lt_epsilon0 m (k - 1 - a₀)) hM_tail_pos hWmax_large
        exact hP₀_large.mono_subset (omega0_opow_mul_natCast_lt_epsilon0 m a₀) hP₀_sub

end RegularDeconstruction

/-! ### 3. Multi-Color Pigeonhole and Generalized Deconstruction
(`cor:regular-deconstruction-improved`) -/

section GeneralizedDeconstruction

/-- Iterated multicolor pigeonhole for $\omega^m \cdot (ak)$-largeness (`1 ≤ k`, `1 ≤ a`,
`0 ∉ Z`): every `k`-coloring `g : ℕ → Fin k` admits an $\omega^m \cdot a$-large monochromatic
subset `H ⊆ Z`. -/
theorem exists_hom_of_isKSLarge_omega0_opow_mul {m a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k)
    {Z : Finset ℕ} (hZ_pos : ∀ z ∈ Z, 0 < z)
    (hZ : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast (a * k) : Ordinal.{u})) Z)
    (g : ℕ → Fin k) :
    ∃ H ⊆ Z, ∃ c : Fin k,
      Finset.IsKSLarge
        ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast a : Ordinal.{u})) H ∧
      ∀ x ∈ H, g x = c := by
  induction k, hk using Nat.le_induction generalizing Z with
  | base =>
    rw [Nat.mul_one] at hZ
    refine ⟨Z, Finset.Subset.rfl, ⟨0, Nat.zero_lt_one⟩, hZ, fun x _ ↦ ?_⟩
    exact Subsingleton.elim _ _
  | succ k hk ih =>
    let Y₀ := Z.filter fun x ↦ (g x).1 < k
    let Y₁ := Z.filter fun x ↦ (g x).1 = k
    have hZeq : Z = Y₀ ∪ Y₁ := by
      ext z
      simp only [Y₀, Y₁, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hz
        have hlt := (g z).2
        by_cases hzk : (g z).1 < k
        · exact Or.inl ⟨hz, hzk⟩
        · exact Or.inr ⟨hz, by omega⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hsep : Ordinal.CNFSeparated
        ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast (a * k) : Ordinal.{u}))
        ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast a : Ordinal.{u})) := by
      refine Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦ ?_)
      rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
        Finsupp.support_single _ (Nat.mul_pos ha hk).ne',
        Finset.mem_singleton] at he₁
      rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
        Finsupp.support_single _ (by omega : a ≠ 0),
        Finset.mem_singleton] at he₂
      subst he₁; subst he₂; exact le_rfl
    have hsplit : (Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) *
        (Nat.cast (a * (k + 1)) : Ordinal.{u}) =
        Ordinal.nadd
          ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast (a * k) : Ordinal.{u}))
          ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast a : Ordinal.{u})) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.cast_add, mul_add,
        Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep]
    rw [hsplit] at hZ
    rcases pigeonhole_v1 (omega0_opow_mul_natCast_lt_epsilon0 m (a * k))
      (omega0_opow_mul_natCast_lt_epsilon0 m a) hZ_pos hZeq hZ with
      ⟨h₀, hY₀_erase⟩ | ⟨h₁, hY₁_erase⟩ | ⟨hY₀_ex, hY₁_ex⟩
    · have hY₀_large : Finset.IsKSLarge
          ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast (a * k) : Ordinal.{u})) Y₀ :=
        hY₀_erase.mono_subset (omega0_opow_mul_natCast_lt_epsilon0 m (a * k))
          (Finset.erase_subset _ _)
      let g' : ℕ → Fin k := fun x ↦
        if h : (g x).1 < k then ⟨(g x).1, h⟩ else ⟨0, hk⟩
      obtain ⟨H, hHY₀, c', hH_large, hc'⟩ :=
        ih (fun z hz ↦ hZ_pos z (Finset.filter_subset _ _ hz)) hY₀_large g'
      refine ⟨H, hHY₀.trans (Finset.filter_subset _ _), ⟨c'.1, Nat.lt_succ_of_lt c'.2⟩,
        hH_large, fun x hx ↦ ?_⟩
      have hxY₀ : (g x).1 < k := (Finset.mem_filter.mp (hHY₀ hx)).2
      have hgx := hc' x hx
      dsimp only [g'] at hgx
      split_ifs at hgx
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hgx)
    · have hY₁_large : Finset.IsKSLarge
          ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast a : Ordinal.{u})) Y₁ :=
        hY₁_erase.mono_subset (omega0_opow_mul_natCast_lt_epsilon0 m a)
          (Finset.erase_subset _ _)
      exact ⟨Y₁, Finset.filter_subset _ _, ⟨k, Nat.lt_succ_self k⟩, hY₁_large,
        fun x hx ↦ Fin.ext (Finset.mem_filter.mp hx).2⟩
    · let g' : ℕ → Fin k := fun x ↦
        if h : (g x).1 < k then ⟨(g x).1, h⟩ else ⟨0, hk⟩
      obtain ⟨H, hHY₀, c', hH_large, hc'⟩ :=
        ih (fun z hz ↦ hZ_pos z (Finset.filter_subset _ _ hz)) hY₀_ex.1 g'
      refine ⟨H, hHY₀.trans (Finset.filter_subset _ _), ⟨c'.1, Nat.lt_succ_of_lt c'.2⟩,
        hH_large, fun x hx ↦ ?_⟩
      have hxY₀ : (g x).1 < k := (Finset.mem_filter.mp (hHY₀ hx)).2
      have hgx := hc' x hx
      dsimp only [g'] at hgx
      split_ifs at hgx
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hgx)

/-- **Generalized deconstruction corollary** (`cor:regular-deconstruction-improved`):
For every $n, k, \ell \ge 1$ and $m \ge 0$, if $X$ is $\omega^{n+m} \cdot (k\ell + 1)$-large and
$k(\ell + 1) \le \min X$, then there exist $d \in \mathbb{N}$ and strictly ordered
$\omega^n \cdot k$-large subsets $B_0 < \dots < B_{d-1} \subseteq X$ such that
$\{\max B_i : i < d\}$ is $\omega^m \cdot \ell$-large. -/
theorem regular_deconstruction_improved {n k l m : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) {X : Finset ℕ}
    (hmin : ∀ hXne : X.Nonempty, k * (l + 1) ≤ X.min' hXne)
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ ((n + m : ℕ) : Ordinal.{u}) *
        (Nat.cast (k * l + 1) : Ordinal.{u})) X) :
    ∃ (d : ℕ) (B : Fin d → Finset ℕ),
      (∀ i, B i ⊆ X) ∧
      (∀ i j, i < j → Finset.StrictBlockLT (B i) (B j)) ∧
      (∃ hB : ∀ i, Finset.IsKSLarge
          ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast k : Ordinal.{u})) (B i),
        Finset.IsKSLarge
          ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast l : Ordinal.{u}))
          (Finset.univ.image fun i ↦
            (B i).max' (isKSLarge_omega0_opow_mul_nonempty hk (hB i)))) := by
  have hXne : X.Nonempty := isKSLarge_omega0_opow_mul_nonempty (by omega : 1 ≤ k * l + 1) hX
  have hX_pos : ∀ x ∈ X, 0 < x := fun x hx ↦ by
    have h2 : 2 ≤ k * (l + 1) := by nlinarith
    have hle := (hmin hXne).trans (Finset.min'_le X x hx)
    omega
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [Nat.add_zero] at hX
    have hkl_large : Finset.IsKSLarge
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast (k * l) : Ordinal.{u})) X := by
      have hsep : Ordinal.CNFSeparated
          ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast (k * l) : Ordinal.{u}))
          ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) :=
        cnfSeparated_omega0_opow_mul_omega0_opow le_rfl (Nat.mul_pos hk hl)
      rw [Nat.cast_succ, mul_add_one, Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep] at hX
      obtain ⟨P₀, _, hP₀_sub, _, _, hP₀_large, _⟩ :=
        splitting_property (omega0_opow_mul_natCast_lt_epsilon0 n (k * l))
          (Ordinal.omega0_opow_lt_epsilon0
            ((Ordinal.natCast_lt_omega0 n).trans (Ordinal.omega0_lt_epsilon 0))) hX_pos hX
      exact hP₀_large.mono_subset (omega0_opow_mul_natCast_lt_epsilon0 n (k * l)) hP₀_sub
    obtain ⟨U, hU_sub, hU_lt, hU_large⟩ := Finset.isKSLarge_omega0_opow_mul_iff.mp hkl_large
    let B : Fin l → Finset ℕ := fun i ↦
      Finset.univ.biUnion fun r : Fin k ↦ U ⟨k * i.1 + r.1, by nlinarith [i.2, r.2]⟩
    have hB_large : ∀ i : Fin l, Finset.IsKSLarge
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast k : Ordinal.{u})) (B i) := by
      intro i
      refine Finset.isKSLarge_omega0_opow_mul_iff.mpr
        ⟨fun r : Fin k ↦ U ⟨k * i.1 + r.1, by nlinarith [i.2, r.2]⟩, ?_, ?_, ?_⟩
      · intro r x hx
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hx⟩
      · intro r₁ r₂ hr; exact hU_lt _ _ (Fin.mk_lt_mk.mpr (by omega))
      · intro r; exact hU_large _
    refine ⟨l, B, ?_, ?_, ⟨hB_large, ?_⟩⟩
    · intro i x hx
      rcases Finset.mem_biUnion.mp hx with ⟨r, _, hxr⟩
      exact hU_sub _ hxr
    · intro i j hij x hx y hy
      rcases Finset.mem_biUnion.mp hx with ⟨r₁, _, hxr₁⟩
      rcases Finset.mem_biUnion.mp hy with ⟨r₂, _, hyr₂⟩
      have hij' : i.1 < j.1 := hij
      exact hU_lt _ _ (Fin.mk_lt_mk.mpr (by nlinarith [r₁.2, r₂.2])) x hxr₁ y hyr₂
    · rw [Nat.cast_zero, Ordinal.opow_zero, one_mul, Finset.isKSLarge_natCast_iff]
      have hinj : Function.Injective (fun i : Fin l ↦
          (B i).max' (isKSLarge_omega0_opow_mul_nonempty hk (hB_large i))) := by
        intro i j heq
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have hblk : Finset.StrictBlockLT (B i) (B j) := by
            intro x hx y hy
            rcases Finset.mem_biUnion.mp hx with ⟨r₁, _, hxr₁⟩
            rcases Finset.mem_biUnion.mp hy with ⟨r₂, _, hyr₂⟩
            have hlt' : i.1 < j.1 := hlt
            exact hU_lt _ _ (Fin.mk_lt_mk.mpr (by nlinarith [r₁.2, r₂.2])) x hxr₁ y hyr₂
          exact absurd heq (ne_of_lt (hblk _ (Finset.max'_mem _ _) _ (Finset.max'_mem _ _)))
        · rfl
        · have hblk : Finset.StrictBlockLT (B j) (B i) := by
            intro x hx y hy
            rcases Finset.mem_biUnion.mp hx with ⟨r₁, _, hxr₁⟩
            rcases Finset.mem_biUnion.mp hy with ⟨r₂, _, hyr₂⟩
            have hgt' : j.1 < i.1 := hgt
            exact hU_lt _ _ (Fin.mk_lt_mk.mpr (by nlinarith [r₁.2, r₂.2])) x hxr₁ y hyr₂
          exact absurd heq (ne_of_gt (hblk _ (Finset.max'_mem _ _) _ (Finset.max'_mem _ _)))
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hkl_pos : 1 ≤ k * l := Nat.mul_pos hk hl
    have hsep_top : Ordinal.CNFSeparated
        ((Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u}) *
          (Nat.cast (k * l) : Ordinal.{u}))
        ((Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u})) :=
      cnfSeparated_omega0_opow_mul_omega0_opow le_rfl hkl_pos
    have hX_nadd : Finset.IsKSLarge
        (Ordinal.nadd
          ((Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u}))
          ((Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u}) *
            (Nat.cast (k * l) : Ordinal.{u}))) X := by
      rw [Ordinal.nadd_comm, ← Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_top]
      rw [Nat.cast_succ, mul_add_one] at hX
      exact hX
    obtain ⟨A, B_big, hAX, hBbigX, hAB, hA_large, hBbig_large⟩ :=
      splitting_property
        (Ordinal.omega0_opow_lt_epsilon0
          ((Ordinal.natCast_lt_omega0 (n + (m' + 1))).trans (Ordinal.omega0_lt_epsilon 0)))
        (omega0_opow_mul_natCast_lt_epsilon0 (n + (m' + 1)) (k * l)) hX_pos hX_nadd
    have hA_succ : Finset.IsKSLarge
        ((Ordinal.omega0.{u}) ^ ((n + 1 : ℕ) : Ordinal.{u})) A :=
      Finset.isKSLarge_omega0_opow_mono (by omega : n + 1 ≤ n + (m' + 1)) hA_large
    rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff] at hA_succ
    obtain ⟨hAne, hA'_large⟩ := hA_succ
    have hmin_ge : k * (l + 1) ≤ A.min' hAne :=
      (hmin hXne).trans (Finset.min'_le X _ (hAX (Finset.min'_mem A hAne)))
    have hA'_pos : ∀ x ∈ A.erase (A.min' hAne), 0 < x :=
      fun x hx ↦ hX_pos x (hAX (Finset.mem_of_mem_erase hx))
    have hsep_A : Ordinal.CNFSeparated
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast (k * (l + 1)) : Ordinal.{u}))
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) *
          (Nat.cast (A.min' hAne - k * (l + 1)) : Ordinal.{u})) := by
      rcases eq_or_ne (A.min' hAne - k * (l + 1)) 0 with hd0 | hd_pos
      · simp [hd0, Ordinal.cnfSeparated_zero_right]
      · refine Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦ ?_)
        rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
          Finsupp.support_single _ (Nat.mul_pos hk (by omega)).ne',
          Finset.mem_singleton] at he₁
        rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
          Finsupp.support_single _ hd_pos,
          Finset.mem_singleton] at he₂
        subst he₁; subst he₂; exact le_rfl
    have hA'_split : (Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) *
        (Nat.cast (A.min' hAne) : Ordinal.{u}) =
        Ordinal.nadd
          ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast (k * (l + 1)) : Ordinal.{u}))
          ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) *
            (Nat.cast (A.min' hAne - k * (l + 1)) : Ordinal.{u})) := by
      have heq : A.min' hAne = k * (l + 1) + (A.min' hAne - k * (l + 1)) := by omega
      conv_lhs => rw [heq]
      rw [Nat.cast_add, mul_add ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})),
        Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_A]
    rw [hA'_split] at hA'_large
    obtain ⟨A₀, _, hA₀_sub, _, _, hA₀_large, _⟩ :=
      splitting_property (omega0_opow_mul_natCast_lt_epsilon0 n (k * (l + 1)))
        (omega0_opow_mul_natCast_lt_epsilon0 n (A.min' hAne - k * (l + 1))) hA'_pos hA'_large
    have hsep_A₀ : Ordinal.CNFSeparated
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast k : Ordinal.{u}))
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast (k * l) : Ordinal.{u})) := by
      refine Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦ ?_)
      rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
        Finsupp.support_single _ (by omega : k ≠ 0),
        Finset.mem_singleton] at he₁
      rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
        Finsupp.support_single _ (Nat.mul_pos hk hl).ne',
        Finset.mem_singleton] at he₂
      subst he₁; subst he₂; exact le_rfl
    have hA₀_eq : (Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) *
        (Nat.cast (k * (l + 1)) : Ordinal.{u}) =
        Ordinal.nadd
          ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast k : Ordinal.{u}))
          ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast (k * l) : Ordinal.{u})) := by
      have heq : k * (l + 1) = k + k * l := by ring
      rw [heq, Nat.cast_add, mul_add ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})),
        Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_A₀]
    rw [hA₀_eq] at hA₀_large
    obtain ⟨X_neg1, C_all, hXneg1_sub, hCall_sub, hXneg1_C, hXneg1_large, hCall_large⟩ :=
      splitting_property (omega0_opow_mul_natCast_lt_epsilon0 n k)
        (omega0_opow_mul_natCast_lt_epsilon0 n (k * l))
        (fun z hz ↦ hA'_pos z (hA₀_sub hz)) hA₀_large
    have hCB_blk : Finset.StrictBlockLT C_all B_big := fun x hx y hy ↦
      hAB x (Finset.mem_of_mem_erase (hA₀_sub (hCall_sub hx))) y hy
    have hsep_CB : Ordinal.CNFSeparated
        ((Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u}) *
          (Nat.cast (k * l) : Ordinal.{u}))
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast (k * l) : Ordinal.{u})) := by
      refine Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦ ?_)
      rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
        Finsupp.support_single _ (Nat.mul_pos hk hl).ne',
        Finset.mem_singleton] at he₁
      rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
        Finsupp.support_single _ (Nat.mul_pos hk hl).ne',
        Finset.mem_singleton] at he₂
      subst he₁; subst he₂
      exact Nat.cast_le.mpr (by omega)
    have hCB_large : Finset.IsKSLarge
        (Ordinal.nadd
          ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast (k * l) : Ordinal.{u}))
          ((Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u}) *
            (Nat.cast (k * l) : Ordinal.{u})))
        (C_all ∪ B_big) := by
      rw [Ordinal.nadd_comm, ← Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_CB]
      exact (Finset.isKSLarge_add_iff_of_cnfSeparated
        (omega0_opow_mul_natCast_lt_epsilon0 (n + (m' + 1)) (k * l))
        (omega0_opow_mul_natCast_lt_epsilon0 n (k * l)) hsep_CB).mpr
        ⟨C_all, B_big, Finset.subset_union_left, Finset.subset_union_right,
          hCB_blk, hCall_large, hBbig_large⟩
    let β : Ordinal.{u} :=
      (Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u}) +
        (Ordinal.omega0.{u}) ^ (n : Ordinal.{u})
    have hβ_eps : β < Ordinal.epsilon.{u} 0 := Ordinal.add_lt_epsilon0
      (Ordinal.omega0_opow_lt_epsilon0
        ((Ordinal.natCast_lt_omega0 (n + (m' + 1))).trans (Ordinal.omega0_lt_epsilon 0)))
      (Ordinal.omega0_opow_lt_epsilon0
        ((Ordinal.natCast_lt_omega0 n).trans (Ordinal.omega0_lt_epsilon 0)))
    let naddIter : ℕ → Ordinal.{u} :=
      Nat.rec 0 (fun _ acc ↦ Ordinal.nadd acc β)
    have hnaddIter_zero : naddIter 0 = 0 := rfl
    have hnaddIter_succ : ∀ r : ℕ, naddIter (r + 1) = Ordinal.nadd (naddIter r) β := fun _ ↦ rfl
    have hβ_nadd : ∀ r : ℕ,
        Ordinal.nadd
          ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast r : Ordinal.{u}))
          ((Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u}) *
            (Nat.cast r : Ordinal.{u})) =
        naddIter r := by
      intro r
      induction r with
      | zero => simp [hnaddIter_zero]
      | succ r ihr =>
        rw [Nat.cast_succ, mul_add_one, mul_add_one]
        have hsep_1 : Ordinal.CNFSeparated
            ((Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u}))
            ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) := by
          simpa using cnfSeparated_omega0_opow_mul_omega0_opow (by omega : n ≤ n + (m' + 1))
            (by omega : 1 ≤ 1)
        have hsep_nr : Ordinal.CNFSeparated
            ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast r : Ordinal.{u}))
            ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) := by
          rcases Nat.eq_zero_or_pos r with rfl | hr_pos
          · simp [Ordinal.cnfSeparated_zero_left]
          · exact cnfSeparated_omega0_opow_mul_omega0_opow le_rfl hr_pos
        have hsep_mr : Ordinal.CNFSeparated
            ((Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u}) *
              (Nat.cast r : Ordinal.{u}))
            ((Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u})) := by
          rcases Nat.eq_zero_or_pos r with rfl | hr_pos
          · simp [Ordinal.cnfSeparated_zero_left]
          · exact cnfSeparated_omega0_opow_mul_omega0_opow le_rfl hr_pos
        rw [Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_nr,
          Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_mr]
        have hβ_eq : β = Ordinal.nadd
            ((Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u}))
            ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) :=
          Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_1
        calc Ordinal.nadd
              (Ordinal.nadd
                ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast r : Ordinal.{u}))
                ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})))
              (Ordinal.nadd
                ((Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u}) *
                  (Nat.cast r : Ordinal.{u}))
                ((Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u})))
            = Ordinal.nadd
                (Ordinal.nadd
                  ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast r : Ordinal.{u}))
                  ((Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u}) *
                    (Nat.cast r : Ordinal.{u})))
                (Ordinal.nadd
                  ((Ordinal.omega0.{u}) ^ ((n + (m' + 1) : ℕ) : Ordinal.{u}))
                  ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}))) := by
              rw [Ordinal.nadd_assoc,
                ← Ordinal.nadd_assoc ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})),
                Ordinal.nadd_comm ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})),
                Ordinal.nadd_assoc, Ordinal.nadd_assoc]
              congr 2
              exact Ordinal.nadd_comm _ _
          _ = naddIter (r + 1) := by
              rw [ihr, ← hβ_eq, hnaddIter_succ]
    have hnaddIter_eps : ∀ r : ℕ, naddIter r < Ordinal.epsilon.{u} 0 := by
      intro r
      induction r with
      | zero => simp [hnaddIter_zero, Ordinal.epsilon_pos 0]
      | succ r ihr =>
        rw [hnaddIter_succ]
        rw [← Ordinal.omega0_opow_epsilon 0] at ihr ⊢
        have hβ' := hβ_eps
        rw [← Ordinal.omega0_opow_epsilon 0] at hβ'
        exact Ordinal.nadd_lt_omega0_opow ihr hβ'
    rw [hβ_nadd (k * l)] at hCB_large
    have hCB_pos : ∀ z ∈ C_all ∪ B_big, 0 < z := fun z hz ↦ by
      rcases Finset.mem_union.mp hz with hzC | hzB
      · exact hA'_pos z (hA₀_sub (hCall_sub hzC))
      · exact hX_pos z (hBbigX hzB)
    have hsplit_blocks : ∀ r (hr : 1 ≤ r) {S : Finset ℕ},
        (∀ z ∈ S, 0 < z) →
        Finset.IsKSLarge (naddIter r) S →
        ∃ (X_blk : Fin r → Finset ℕ),
          (∀ i, X_blk i ⊆ S) ∧
          (∀ i j, i < j → Finset.StrictBlockLT (X_blk i) (X_blk j)) ∧
          (∀ i, Finset.IsKSLarge β (X_blk i)) := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base =>
        intro S _ hS
        have h1 : naddIter 1 = β := Ordinal.zero_nadd β
        rw [h1] at hS
        exact ⟨fun _ ↦ S, fun _ ↦ Finset.Subset.rfl,
          fun i j hij ↦ absurd hij (by omega), fun _ ↦ hS⟩
      | succ r hr ihr =>
        intro S hS_pos hS
        rw [hnaddIter_succ] at hS
        obtain ⟨S_init, S_last, hSinit_sub, hSlast_sub, hS_lt, hSinit_large, hSlast_large⟩ :=
          splitting_property (hnaddIter_eps r) hβ_eps hS_pos hS
        obtain ⟨X_init, hXinit_sub, hXinit_lt, hXinit_large⟩ :=
          ihr (fun z hz ↦ hS_pos z (hSinit_sub hz)) hSinit_large
        let X_ext : Fin (r + 1) → Finset ℕ := fun i ↦
          if hi : i.1 < r then X_init ⟨i.1, hi⟩ else S_last
        refine ⟨X_ext, ?_, ?_, ?_⟩
        · intro i
          dsimp only [X_ext]
          split_ifs with hi
          · exact (hXinit_sub ⟨i.1, hi⟩).trans hSinit_sub
          · exact hSlast_sub
        · intro i₁ i₂ hij x hx y hy
          dsimp only [X_ext] at hx hy
          split_ifs at hx with hi₁ <;> split_ifs at hy with hi₂
          · exact hXinit_lt ⟨i₁.1, hi₁⟩ ⟨i₂.1, hi₂⟩ (Fin.mk_lt_mk.mpr hij) x hx y hy
          · exact hS_lt x (hXinit_sub ⟨i₁.1, hi₁⟩ hx) y hy
          · omega
          · omega
        · intro i
          dsimp only [X_ext]
          split_ifs with hi
          · exact hXinit_large ⟨i.1, hi⟩
          · exact hSlast_large
    obtain ⟨X_blk, hXblk_sub, hXblk_lt, hXblk_large⟩ :=
      hsplit_blocks (k * l) hkl_pos hCB_pos hCB_large
    have hdecomp : ∀ i : Fin (k * l),
        ∃ (d_i : ℕ) (U_i : Fin d_i → Finset ℕ),
          (∀ j, U_i j ⊆ X_blk i) ∧
          (∀ j₁ j₂, j₁ < j₂ → Finset.StrictBlockLT (U_i j₁) (U_i j₂)) ∧
          (∃ hU_i : ∀ j, Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) (U_i j),
            Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ ((m' + 1 : ℕ) : Ordinal.{u}))
              (Finset.univ.image fun j ↦
                (U_i j).max' (isKSLarge_omega0_opow_nonempty (hU_i j)))) := by
      intro i
      obtain ⟨d_i, U_i, _, hU_sub, _, hU_lt, _, ⟨hU_large, _, hUmax_large⟩⟩ :=
        regular_deconstruction (hXblk_large i)
      exact ⟨d_i, U_i, hU_sub, hU_lt, ⟨hU_large, hUmax_large⟩⟩
    choose d_seq U_seq hU_sub hU_lt hU_ex using hdecomp
    have hU_large : ∀ i j,
        Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) (U_seq i j) :=
      fun i j ↦ (hU_ex i).1 j
    have hUmax_large : ∀ i,
        Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ ((m' + 1 : ℕ) : Ordinal.{u}))
          (Finset.univ.image fun j ↦
            (U_seq i j).max' (isKSLarge_omega0_opow_nonempty (hU_large i j))) :=
      fun i ↦ (hU_ex i).2
    let P := Σ i : Fin (k * l), Fin (d_seq i)
    let fP : P → ℕ := fun p ↦
      (U_seq p.1 p.2).max' (isKSLarge_omega0_opow_nonempty (hU_large p.1 p.2))
    let rLex : P → P → Prop := fun p q ↦
      ∃ (h : p.1 = q.1), h ▸ p.2 < q.2
    have hP_lt : ∀ p q : P,
        (p.1 < q.1 ∨ rLex p q) →
        Finset.StrictBlockLT (U_seq p.1 p.2) (U_seq q.1 q.2) := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ (hlt | ⟨h1, hlt⟩) x hx y hy
      · exact hXblk_lt i₁ i₂ hlt x (hU_sub i₁ j₁ hx) y (hU_sub i₂ j₂ hy)
      · dsimp at h1
        subst h1
        exact hU_lt i₁ j₁ j₂ hlt x hx y hy
    have hfP_strict : ∀ p q : P,
        (p.1 < q.1 ∨ rLex p q) → fP p < fP q := fun p q hpq ↦
      hP_lt p q hpq _ (Finset.max'_mem _ _) _ (Finset.max'_mem _ _)
    have hfP_inj : Function.Injective fP := by
      intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
      · exact absurd heq (ne_of_lt (hfP_strict _ _ (Or.inl hi)))
      · rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
        · exact absurd heq (ne_of_lt (hfP_strict _ _ (Or.inr ⟨rfl, hj⟩)))
        · rfl
        · exact absurd heq (ne_of_gt (hfP_strict _ _ (Or.inr ⟨rfl, hj⟩)))
      · exact absurd heq (ne_of_gt (hfP_strict _ _ (Or.inl hi)))
    let Z_max : Finset ℕ := Finset.univ.image fP
    have hZmax_large : Finset.IsKSLarge
        ((Ordinal.omega0.{u}) ^ ((m' + 1 : ℕ) : Ordinal.{u}) *
          (Nat.cast (k * l) : Ordinal.{u})) Z_max := by
      refine Finset.isKSLarge_omega0_opow_mul_iff.mpr
        ⟨fun i : Fin (k * l) ↦ Finset.univ.image fun j : Fin (d_seq i) ↦ fP (⟨i, j⟩ : P),
          ?_, ?_, hUmax_large⟩
      · intro i x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact Finset.mem_image_of_mem fP (Finset.mem_univ (⟨i, j⟩ : P))
      · intro i₁ i₂ hi x hx y hy
        rcases Finset.mem_image.mp hx with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨j₂, _, rfl⟩
        exact hfP_strict ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ (Or.inl hi)
    have hZmax_pos : ∀ z ∈ Z_max, 0 < z := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨p, _, rfl⟩
      exact hCB_pos _ (hXblk_sub p.1 (hU_sub p.1 p.2 (Finset.max'_mem _ _)))
    have hZmax_card : Z_max.card = Fintype.card P :=
      Finset.card_image_of_injective Finset.univ hfP_inj
    let embZ : Fin (Fintype.card P) ↪o ℕ := Z_max.orderEmbOfFin hZmax_card
    let W_enum_fn : Fin (Fintype.card P) → P := fun r ↦
      Classical.choose (Finset.mem_image.mp (Finset.orderEmbOfFin_mem Z_max hZmax_card r))
    have hW_enum_fP : ∀ r : Fin (Fintype.card P), fP (W_enum_fn r) = embZ r := fun r ↦
      (Classical.choose_spec (Finset.mem_image.mp
        (Finset.orderEmbOfFin_mem Z_max hZmax_card r))).2
    have hW_enum_inj : Function.Injective W_enum_fn := by
      intro r₁ r₂ heq
      have h1 : embZ r₁ = embZ r₂ := by rw [← hW_enum_fP r₁, ← hW_enum_fP r₂, heq]
      exact embZ.injective h1
    let W_enum : Fin (Fintype.card P) ≃ P :=
      Equiv.ofBijective W_enum_fn ((Fintype.bijective_iff_injective_and_card W_enum_fn).mpr
        ⟨hW_enum_inj, Fintype.card_fin _⟩)
    have hW_enum_mono : ∀ r₁ r₂ : Fin (Fintype.card P), r₁ < r₂ →
        Finset.StrictBlockLT (U_seq (W_enum r₁).1 (W_enum r₁).2)
          (U_seq (W_enum r₂).1 (W_enum r₂).2) := by
      intro r₁ r₂ hr
      have hlt_fP : fP (W_enum r₁) < fP (W_enum r₂) := by
        change fP (W_enum_fn r₁) < fP (W_enum_fn r₂)
        rw [hW_enum_fP r₁, hW_enum_fP r₂]
        exact embZ.strictMono hr
      let p₁ := W_enum r₁
      let p₂ := W_enum r₂
      rcases lt_trichotomy p₁.1 p₂.1 with hi | hi | hi
      · exact hP_lt p₁ p₂ (Or.inl hi)
      · rcases lt_trichotomy (hi ▸ p₁.2) p₂.2 with hj | hj | hj
        · exact hP_lt p₁ p₂ (Or.inr ⟨hi, hj⟩)
        · have hp_eq : p₁ = p₂ := by
            rcases p₁ with ⟨i₁, j₁⟩
            rcases p₂ with ⟨i₂, j₂⟩
            dsimp at hi hj
            subst hi
            subst hj
            rfl
          have hlt' : fP p₁ < fP p₂ := hlt_fP
          rw [hp_eq] at hlt'
          exact (lt_irrefl _ hlt').elim
        · have hj' : hi.symm ▸ p₂.2 < p₁.2 := by
            rcases p₁ with ⟨i₁, j₁⟩
            rcases p₂ with ⟨i₂, j₂⟩
            dsimp at hi hj
            subst hi
            exact hj
          exact absurd hlt_fP (lt_asymm (hfP_strict p₂ p₁ (Or.inr ⟨hi.symm, hj'⟩)))
      · exact absurd hlt_fP (lt_asymm (hfP_strict p₂ p₁ (Or.inl hi)))
    let g_col : ℕ → Fin k := fun x ↦
      if hx : x ∈ Z_max then
        let r : Fin (Fintype.card P) := W_enum.symm (Classical.choose (Finset.mem_image.mp hx))
        ⟨r.1 % k, Nat.mod_lt r.1 hk⟩
      else ⟨0, hk⟩
    have hg_col_spec : ∀ r : Fin (Fintype.card P),
        g_col (fP (W_enum r)) = ⟨r.1 % k, Nat.mod_lt r.1 hk⟩ := by
      intro r
      have hmem : fP (W_enum r) ∈ Z_max :=
        Finset.mem_image_of_mem fP (Finset.mem_univ (W_enum r))
      dsimp only [g_col]
      split_ifs
      have hch := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
      have hp_eq : Classical.choose (Finset.mem_image.mp hmem) = W_enum r := hfP_inj hch
      have hr_eq : W_enum.symm (Classical.choose (Finset.mem_image.mp hmem)) = r := by
        rw [hp_eq, Equiv.symm_apply_apply]
      exact Fin.ext (congrArg (fun s : Fin (Fintype.card P) ↦ s.1 % k) hr_eq)
    rw [mul_comm k l] at hZmax_large
    obtain ⟨H, hHZmax, c₀, hH_large, hH_hom⟩ :=
      exists_hom_of_isKSLarge_omega0_opow_mul hl hk hZmax_pos hZmax_large g_col
    let d := H.card
    let embH : Fin d ↪o ℕ := H.orderEmbOfFin rfl
    have hembH_Z : ∀ s : Fin d, embH s ∈ Z_max :=
      fun s ↦ hHZmax (Finset.orderEmbOfFin_mem H rfl s)
    let r_idx : Fin d → Fin (Fintype.card P) := fun s ↦
      W_enum.symm (Classical.choose (Finset.mem_image.mp (hembH_Z s)))
    have hr_idx_spec : ∀ s : Fin d, fP (W_enum (r_idx s)) = embH s := by
      intro s
      dsimp only [r_idx]
      rw [Equiv.apply_symm_apply]
      exact (Classical.choose_spec (Finset.mem_image.mp (hembH_Z s))).2
    have hr_idx_mono : StrictMono r_idx := by
      intro s₁ s₂ hs
      have hlt : fP (W_enum (r_idx s₁)) < fP (W_enum (r_idx s₂)) := by
        rw [hr_idx_spec s₁, hr_idx_spec s₂]
        exact embH.strictMono hs
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
      · rw [heq] at hlt; exact lt_irrefl _ hlt
      · exact lt_asymm hlt (hW_enum_mono _ _ hgt _ (Finset.max'_mem _ _) _ (Finset.max'_mem _ _))
    have hd_pos : 0 < d :=
      Finset.card_pos.mpr (isKSLarge_omega0_opow_mul_nonempty hl hH_large)
    let H_blk : Fin d → Finset ℕ := fun s ↦
      if hs0 : s.1 = 0 then
        X_neg1 ∪ U_seq (W_enum (r_idx s)).1 (W_enum (r_idx s)).2
      else
        let prev : Fin d := ⟨s.1 - 1, by omega⟩
        Finset.univ.biUnion fun r : Fin (Fintype.card P) ↦
          if (r_idx prev).1 < r.1 ∧ r.1 ≤ (r_idx s).1 then
            U_seq (W_enum r).1 (W_enum r).2
          else ∅
    have hXneg1_lt_U : ∀ r : Fin (Fintype.card P),
        Finset.StrictBlockLT X_neg1 (U_seq (W_enum r).1 (W_enum r).2) := by
      intro r x hx y hy
      rcases Finset.mem_union.mp (hXblk_sub _ (hU_sub (W_enum r).1 (W_enum r).2 hy)) with hyC | hyB
      · exact hXneg1_C x hx y hyC
      · exact hAB x (Finset.mem_of_mem_erase (hA₀_sub (hXneg1_sub hx))) y hyB
    have hHblk_large : ∀ s : Fin d, Finset.IsKSLarge
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast k : Ordinal.{u})) (H_blk s) := by
      intro s
      dsimp only [H_blk]
      split_ifs with hs0
      · exact hXneg1_large.mono_subset (omega0_opow_mul_natCast_lt_epsilon0 n k)
          Finset.subset_union_left
      · let prev : Fin d := ⟨s.1 - 1, by omega⟩
        have hprev_lt : prev < s := Fin.mk_lt_mk.mpr (by omega)
        have hr_lt : (r_idx prev).1 < (r_idx s).1 := hr_idx_mono hprev_lt
        have hc_prev := hH_hom (embH prev) (Finset.orderEmbOfFin_mem H rfl prev)
        have hc_s := hH_hom (embH s) (Finset.orderEmbOfFin_mem H rfl s)
        rw [← hr_idx_spec prev, hg_col_spec] at hc_prev
        rw [← hr_idx_spec s, hg_col_spec] at hc_s
        have hmod_eq : (r_idx prev).1 % k = (r_idx s).1 % k :=
          congrArg Fin.val (hc_prev.trans hc_s.symm)
        have hstep_k : (r_idx prev).1 + k ≤ (r_idx s).1 := by
          have hdiv1 := Nat.div_add_mod (r_idx prev).1 k
          have hdiv2 := Nat.div_add_mod (r_idx s).1 k
          have hq : (r_idx prev).1 / k < (r_idx s).1 / k := by nlinarith
          nlinarith
        dsimp only [prev] at hstep_k
        refine Finset.isKSLarge_omega0_opow_mul_iff.mpr
          ⟨fun t : Fin k ↦
              U_seq (W_enum ⟨(r_idx ⟨s.1 - 1, by omega⟩).1 + 1 + t.1, by omega⟩).1
                (W_enum ⟨(r_idx ⟨s.1 - 1, by omega⟩).1 + 1 + t.1, by omega⟩).2, ?_, ?_, ?_⟩
        · intro t x hx
          refine Finset.mem_biUnion.mpr
            ⟨⟨(r_idx ⟨s.1 - 1, by omega⟩).1 + 1 + t.1, by omega⟩, Finset.mem_univ _, ?_⟩
          split_ifs with hcond
          · exact hx
          · exfalso; dsimp only at hcond; exact hcond ⟨by omega, by omega⟩
        · intro t₁ t₂ ht
          exact hW_enum_mono _ _ (Fin.mk_lt_mk.mpr (by omega))
        · intro t
          exact hU_large _ _
    have hHblk_max : ∀ s : Fin d,
        (H_blk s).max' (isKSLarge_omega0_opow_mul_nonempty hk (hHblk_large s)) = embH s := by
      intro s
      have hU_mem_Hblk : U_seq (W_enum (r_idx s)).1 (W_enum (r_idx s)).2 ⊆ H_blk s := by
        dsimp only [H_blk]
        split_ifs with hs0
        · exact Finset.subset_union_right
        · intro x hx
          refine Finset.mem_biUnion.mpr ⟨r_idx s, Finset.mem_univ _, ?_⟩
          have hr_lt : (r_idx ⟨s.1 - 1, by omega⟩).1 < (r_idx s).1 :=
            hr_idx_mono (Fin.mk_lt_mk.mpr (by omega))
          split_ifs with hcond
          · exact hx
          · exfalso; exact hcond ⟨hr_lt, le_rfl⟩
      have hle : embH s ≤
          (H_blk s).max' (isKSLarge_omega0_opow_mul_nonempty hk (hHblk_large s)) := by
        rw [← hr_idx_spec s]
        exact Finset.le_max' (H_blk s) _ (hU_mem_Hblk (Finset.max'_mem _ _))
      have hge :
          (H_blk s).max' (isKSLarge_omega0_opow_mul_nonempty hk (hHblk_large s)) ≤ embH s := by
        refine (Finset.max'_le_iff _ _).mpr fun x hx ↦ ?_
        rw [← hr_idx_spec s]
        dsimp only [H_blk] at hx
        split_ifs at hx with hs0
        · rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact (hXneg1_lt_U (r_idx s) x hx1 _ (Finset.max'_mem _ _)).le
          · exact Finset.le_max' _ x hx2
        · rcases Finset.mem_biUnion.mp hx with ⟨r, _, hxr⟩
          split_ifs at hxr with hcond
          · rcases eq_or_lt_of_le hcond.2 with heq | hlt
            · have hr_eq : r = r_idx s := Fin.ext heq
              subst hr_eq; exact Finset.le_max' _ x hxr
            · exact (hW_enum_mono r (r_idx s) (Fin.mk_lt_mk.mpr hlt) x hxr _
                (Finset.max'_mem _ _)).le
          · exact (Finset.notMem_empty x hxr).elim
      exact le_antisymm hge hle
    refine ⟨d, H_blk, ?_, ?_, ⟨hHblk_large, ?_⟩⟩
    · intro s x hx
      dsimp only [H_blk] at hx
      split_ifs at hx with hs0
      · rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact hAX (Finset.mem_of_mem_erase (hA₀_sub (hXneg1_sub hx1)))
        · rcases Finset.mem_union.mp (hXblk_sub _ (hU_sub _ _ hx2)) with hxC | hxB
          · exact hAX (Finset.mem_of_mem_erase (hA₀_sub (hCall_sub hxC)))
          · exact hBbigX hxB
      · rcases Finset.mem_biUnion.mp hx with ⟨r, _, hxr⟩
        split_ifs at hxr with hcond
        · rcases Finset.mem_union.mp (hXblk_sub _ (hU_sub _ _ hxr)) with hxC | hxB
          · exact hAX (Finset.mem_of_mem_erase (hA₀_sub (hCall_sub hxC)))
          · exact hBbigX hxB
        · exact (Finset.notMem_empty x hxr).elim
    · intro s₁ s₂ hs x hx y hy
      have hs₂_ne : s₂.1 ≠ 0 := by omega
      dsimp only [H_blk] at hy
      split_ifs at hy with hs₂0
      · exact (hs₂_ne hs₂0).elim
      · rcases Finset.mem_biUnion.mp hy with ⟨r₂, _, hyr₂⟩
        split_ifs at hyr₂ with hcond₂
        · have hr₁_lt_r₂ : (r_idx s₁).1 < r₂.1 := by
            have hle1 : s₁.1 ≤ s₂.1 - 1 := by omega
            have hle2 : (r_idx s₁).1 ≤ (r_idx ⟨s₂.1 - 1, by omega⟩).1 :=
              (hr_idx_mono.monotone (Fin.mk_le_mk.mpr hle1))
            omega
          dsimp only [H_blk] at hx
          split_ifs at hx with hs₁0
          · rcases Finset.mem_union.mp hx with hx1 | hx2
            · exact hXneg1_lt_U r₂ x hx1 y hyr₂
            · exact hW_enum_mono (r_idx s₁) r₂ (Fin.mk_lt_mk.mpr hr₁_lt_r₂) x hx2 y hyr₂
          · rcases Finset.mem_biUnion.mp hx with ⟨r₁, _, hxr₁⟩
            split_ifs at hxr₁ with hcond₁
            · exact hW_enum_mono r₁ r₂ (Fin.mk_lt_mk.mpr (by omega)) x hxr₁ y hyr₂
            · exact (Finset.notMem_empty x hxr₁).elim
        · exact (Finset.notMem_empty y hyr₂).elim
    · have himg : (Finset.univ.image fun s : Fin d ↦
          (H_blk s).max' (isKSLarge_omega0_opow_mul_nonempty hk (hHblk_large s))) = H := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, hHblk_max]
        constructor
        · rintro ⟨s, rfl⟩; exact Finset.orderEmbOfFin_mem H rfl s
        · intro hx
          have hmem : x ∈ Set.range embH := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hx
          rcases hmem with ⟨s, rfl⟩; exact ⟨s, rfl⟩
      rw [himg]
      exact hH_large

end GeneralizedDeconstruction

/-! ### 4. Sparsity Extraction Lemma (`lem:sparsity-simplified`) -/

section SparsityExtraction

/-- **Sparsity extraction lemma** (`lem:sparsity-simplified`):
For every $\ell \ge 1$ and $m \ge 0$, if $X$ is $\omega^{m+3}$-large and $3\ell + 2 \le \min X$,
then there exists an $\omega^2 \cdot 3$-sparse, $\omega^m \cdot \ell + 1$-large subset
$Y \subseteq X$. -/
theorem sparsity_simplified {l m : ℕ} (hl : 1 ≤ l) {X : Finset ℕ}
    (hmin : ∀ hXne : X.Nonempty, 3 * l + 2 ≤ X.min' hXne)
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ ((m + 3 : ℕ) : Ordinal.{u})) X) :
    ∃ Y ⊆ X,
      IsKSSparse
        ((Ordinal.omega0.{u}) ^ (2 : Ordinal.{u}) * (Nat.cast 3 : Ordinal.{u})) Y ∧
      Finset.IsKSLarge
        ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast l : Ordinal.{u}) + 1) Y := by
  have hX_succ : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ (((m + 2) + 1 : ℕ) : Ordinal.{u})) X := hX
  rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff] at hX_succ
  obtain ⟨hXne, hX'_large⟩ := hX_succ
  set x₀ : ℕ := X.min' hXne
  have hx₀_ge : 3 * l + 2 ≤ x₀ := hmin hXne
  have hX'_pos : ∀ z ∈ X.erase x₀, 0 < z := fun z hz ↦ by
    have hlt : x₀ < z := lt_of_le_of_ne (Finset.min'_le X z (Finset.mem_of_mem_erase hz))
      (Ne.symm (Finset.ne_of_mem_erase hz))
    omega
  have hsep_x₀ : Ordinal.CNFSeparated
      ((Ordinal.omega0.{u}) ^ ((m + 2 : ℕ) : Ordinal.{u}) *
        (Nat.cast (3 * l + 2) : Ordinal.{u}))
      ((Ordinal.omega0.{u}) ^ ((m + 2 : ℕ) : Ordinal.{u}) *
        (Nat.cast (x₀ - (3 * l + 2)) : Ordinal.{u})) := by
    rcases eq_or_ne (x₀ - (3 * l + 2)) 0 with hd0 | hd_pos
    · simp [hd0, Ordinal.cnfSeparated_zero_right]
    · refine Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦ ?_)
      rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
        Finsupp.support_single _ (by omega : 3 * l + 2 ≠ 0),
        Finset.mem_singleton] at he₁
      rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
        Finsupp.support_single _ hd_pos,
        Finset.mem_singleton] at he₂
      subst he₁; subst he₂; exact le_rfl
  have hx₀_split : (Ordinal.omega0.{u}) ^ ((m + 2 : ℕ) : Ordinal.{u}) *
      (Nat.cast x₀ : Ordinal.{u}) =
      Ordinal.nadd
        ((Ordinal.omega0.{u}) ^ ((m + 2 : ℕ) : Ordinal.{u}) *
          (Nat.cast (3 * l + 2) : Ordinal.{u}))
        ((Ordinal.omega0.{u}) ^ ((m + 2 : ℕ) : Ordinal.{u}) *
          (Nat.cast (x₀ - (3 * l + 2)) : Ordinal.{u})) := by
    have heq : x₀ = 3 * l + 2 + (x₀ - (3 * l + 2)) := by omega
    conv_lhs => rw [heq]
    rw [Nat.cast_add (3 * l + 2),
      mul_add ((Ordinal.omega0.{u}) ^ ((m + 2 : ℕ) : Ordinal.{u})),
      Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_x₀]
  rw [hx₀_split] at hX'_large
  obtain ⟨X₁, _, hX₁_sub, _, _, hX₁_large, _⟩ :=
    splitting_property (omega0_opow_mul_natCast_lt_epsilon0 (m + 2) (3 * l + 2))
      (omega0_opow_mul_natCast_lt_epsilon0 (m + 2) (x₀ - (3 * l + 2))) hX'_pos hX'_large
  have hsep_AB : Ordinal.CNFSeparated
      ((Ordinal.omega0.{u}) ^ ((m + 2 : ℕ) : Ordinal.{u}))
      ((Ordinal.omega0.{u}) ^ ((m + 2 : ℕ) : Ordinal.{u}) *
        (Nat.cast (3 * l + 1) : Ordinal.{u})) := by
    refine Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦ ?_)
    have h1 : (Ordinal.omega0.{u}) ^ ((m + 2 : ℕ) : Ordinal.{u}) =
        (Ordinal.omega0.{u}) ^ ((m + 2 : ℕ) : Ordinal.{u}) * (Nat.cast 1 : Ordinal.{u}) := by
      simp
    rw [h1, Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ Nat.one_ne_zero,
      Finset.mem_singleton] at he₁
    rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast,
      Finsupp.support_single _ (by omega : 3 * l + 1 ≠ 0),
      Finset.mem_singleton] at he₂
    subst he₁; subst he₂; exact le_rfl
  have h3l2_split : (Ordinal.omega0.{u}) ^ ((m + 2 : ℕ) : Ordinal.{u}) *
      (Nat.cast (3 * l + 2) : Ordinal.{u}) =
      Ordinal.nadd
        ((Ordinal.omega0.{u}) ^ ((m + 2 : ℕ) : Ordinal.{u}))
        ((Ordinal.omega0.{u}) ^ ((m + 2 : ℕ) : Ordinal.{u}) *
          (Nat.cast (3 * l + 1) : Ordinal.{u})) := by
    have heq : 3 * l + 2 = 1 + (3 * l + 1) := by omega
    rw [heq, Nat.cast_add 1, mul_add ((Ordinal.omega0.{u}) ^ ((m + 2 : ℕ) : Ordinal.{u})),
      Nat.cast_one, mul_one, Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_AB]
  rw [h3l2_split] at hX₁_large
  obtain ⟨A, B, hA_sub, hB_sub, hAB, hA_large, hB_large⟩ :=
    splitting_property
      (Ordinal.omega0_opow_lt_epsilon0
        ((Ordinal.natCast_lt_omega0 (m + 2)).trans (Ordinal.omega0_lt_epsilon 0)))
      (omega0_opow_mul_natCast_lt_epsilon0 (m + 2) (3 * l + 1))
      (fun z hz ↦ hX'_pos z (hX₁_sub hz)) hX₁_large
  have hAne : A.Nonempty := isKSLarge_omega0_opow_nonempty hA_large
  have hAmin : 3 * l + 2 ≤ A.min' hAne := by
    have hmemX' := hX₁_sub (hA_sub (Finset.min'_mem A hAne))
    have hgt : x₀ < A.min' hAne := lt_of_le_of_ne
      (Finset.min'_le X _ (Finset.mem_of_mem_erase hmemX'))
      (Ne.symm (Finset.ne_of_mem_erase hmemX'))
    omega
  have hAmax : (3 * l + 2) * (m + 2) ≤ A.max' hAne :=
    max_ge_mul_of_isKSLarge_omega0_opow (by omega : 2 ≤ 3 * l + 2) hAne hAmin hA_large
  have hBmin : ∀ hBne : B.Nonempty, 3 * (l + 1) ≤ B.min' hBne := by
    intro hBne
    have hlt : A.max' hAne < B.min' hBne :=
      hAB _ (Finset.max'_mem A hAne) _ (Finset.min'_mem B hBne)
    nlinarith
  have hB_exp : (Ordinal.omega0.{u}) ^ ((2 + m : ℕ) : Ordinal.{u}) *
      (Nat.cast (3 * l + 1) : Ordinal.{u}) =
      (Ordinal.omega0.{u}) ^ ((m + 2 : ℕ) : Ordinal.{u}) *
        (Nat.cast (3 * l + 1) : Ordinal.{u}) := by
    rw [Nat.add_comm 2 m]
  rw [← hB_exp] at hB_large
  obtain ⟨d, W, hW_sub, hW_lt, ⟨hW_large, hZ_large⟩⟩ :=
    regular_deconstruction_improved (by omega : 1 ≤ 3) hl hBmin hB_large
  let hWne : ∀ i : Fin d, (W i).Nonempty :=
    fun i ↦ isKSLarge_omega0_opow_mul_nonempty (by omega : 1 ≤ 3) (hW_large i)
  let Z : Finset ℕ := Finset.univ.image fun i : Fin d ↦ (W i).max' (hWne i)
  have hx₀_lt_Z : ∀ z ∈ Z, x₀ < z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    have hmemB : (W i).max' (hWne i) ∈ B := hW_sub i (Finset.max'_mem _ (hWne i))
    have hmemX' := hX₁_sub (hB_sub hmemB)
    exact lt_of_le_of_ne (Finset.min'_le X _ (Finset.mem_of_mem_erase hmemX'))
      (Ne.symm (Finset.ne_of_mem_erase hmemX'))
  refine ⟨insert x₀ Z, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzZ
    · exact Finset.min'_mem X hXne
    · rcases Finset.mem_image.mp hzZ with ⟨i, _, rfl⟩
      exact Finset.mem_of_mem_erase (hX₁_sub (hB_sub (hW_sub i (Finset.max'_mem _ (hWne i)))))
  · intro u hu v hv huv
    rcases Finset.mem_insert.mp hv with rfl | hvZ
    · rcases Finset.mem_insert.mp hu with rfl | huZ
      · exact absurd huv (lt_irrefl _)
      · exact absurd huv (not_lt_of_gt (hx₀_lt_Z u huZ))
    · rcases Finset.mem_image.mp hvZ with ⟨j, _, rfl⟩
      have hWj_sub_Ioc : W j ⊆ Finset.Ioc u ((W j).max' (hWne j)) := by
        intro w hw
        rw [Finset.mem_Ioc]
        refine ⟨?_, Finset.le_max' (W j) w hw⟩
        rcases Finset.mem_insert.mp hu with rfl | huZ
        · have hmemX' := hX₁_sub (hB_sub (hW_sub j hw))
          exact lt_of_le_of_ne (Finset.min'_le X w (Finset.mem_of_mem_erase hmemX'))
            (Ne.symm (Finset.ne_of_mem_erase hmemX'))
        · rcases Finset.mem_image.mp huZ with ⟨i, _, rfl⟩
          have hij : i < j := by
            by_contra hle
            rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
            · exact lt_irrefl _ huv
            · exact lt_asymm huv (hW_lt j i hgt _ (Finset.max'_mem _ _) _ (Finset.max'_mem _ _))
          exact hW_lt i j hij _ (Finset.max'_mem _ (hWne i)) w hw
      exact (hW_large j).mono_subset (omega0_opow_mul_natCast_lt_epsilon0 2 3) hWj_sub_Ioc
  · have hYne : (insert x₀ Z).Nonempty := Finset.insert_nonempty _ _
    have hY_min : (insert x₀ Z).min' hYne = x₀ := by
      apply le_antisymm
      · exact Finset.min'_le _ x₀ (Finset.mem_insert_self _ _)
      · exact (Finset.le_min'_iff _ _).mpr fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hzZ
          · exact le_rfl
          · exact (hx₀_lt_Z z hzZ).le
    have hY_erase : (insert x₀ Z).erase x₀ = Z :=
      Finset.erase_insert fun hmem ↦ (hx₀_lt_Z x₀ hmem).false
    rw [Finset.isKSLarge_add_one_iff (omega0_opow_mul_natCast_lt_epsilon0 m l)]
    refine ⟨hYne, ?_⟩
    rw [hY_min, hY_erase]
    exact hZ_large

end SparsityExtraction

end Papers.arxiv_2602_08778
