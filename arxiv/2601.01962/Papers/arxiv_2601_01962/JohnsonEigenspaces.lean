module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finn A. Steinke, Luis M. B. Varona,
   "Efficient spectral bounds on the chromatic number of Hamming, Johnson, and Kneser graph
   powers", arXiv:2601.01962, https://arxiv.org/abs/2601.01962. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01962.JohnsonScheme

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 2): Harmonic Eigenspaces and Eberlein Diagonalization

Proves the simultaneous Eberlein diagonalization of the Johnson association scheme basis matrices
`johnsonBasisMatrix n k i` (`main.tex:552, 589`) on the harmonic eigenspaces
`johnsonEigenspace n k j` (`0 ≤ j ≤ k`, `2 * k ≤ n`) under standard Lean axioms.

## Main declarations

- `johnsonEigenspace`, `iSup_johnsonEigenspace_eq_top`, `mem_johnsonEigenspace_zero_const_one`,
  `exists_ne_zero_mem_johnsonEigenspace`, `johnsonBasisMatrix_mulVec_eigenspace`

## Source correspondence

- `main.tex:552, 589` (`\label{lemma:4.2}` proof): harmonic eigenspace decomposition and Eberlein
  eigenvalue evaluation on `johnsonBasisMatrix n k i`.
-/

public section

namespace Papers.arxiv_2601_01962

/-! ### Harmonic Eigenspaces and Eberlein Diagonalization (`2 * k ≤ n`) -/

section HarmonicEigenspaces

open scoped Matrix

private lemma range_transpose_sup_ker_eq_top {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) :
    LinearMap.range Mᵀ.mulVecLin ⊔ LinearMap.ker M.mulVecLin = ⊤ := by
  classical
  let R := LinearMap.range Mᵀ.mulVecLin
  let K := LinearMap.ker M.mulVecLin
  have hinf : R ⊓ K = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v ⟨hvR, hvK⟩
    rcases LinearMap.mem_range.mp hvR with ⟨w, hw⟩
    have hKv : M *ᵥ v = 0 := LinearMap.mem_ker.mp hvK
    have hdot : dotProduct v v = 0 := by
      calc dotProduct v v = dotProduct (Mᵀ *ᵥ w) v := by rw [← hw]; rfl
        _ = dotProduct (w ᵥ* M) v := by rw [Matrix.mulVec_transpose]
        _ = dotProduct w (M *ᵥ v) := (Matrix.dotProduct_mulVec w M v).symm
        _ = 0 := by rw [hKv, dotProduct_zero]
    ext j
    by_contra hvj
    have hpos : 0 < v j * v j := mul_self_pos.mpr hvj
    have hsum_pos : 0 < ∑ x : J, v x * v x :=
      Finset.sum_pos' (fun x _ ↦ mul_self_nonneg (v x)) ⟨j, Finset.mem_univ j, hpos⟩
    change ∑ x : J, v x * v x = 0 at hdot
    linarith
  have hdim : Module.finrank ℝ (R ⊔ K : Submodule ℝ (J → ℝ)) = Module.finrank ℝ (J → ℝ) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq R K
    rw [hinf, finrank_bot, add_zero] at hsup
    have hrk : Module.finrank ℝ R = Module.finrank ℝ (LinearMap.range M.mulVecLin) :=
      M.rank_transpose
    rw [hsup, hrk, LinearMap.finrank_range_add_finrank_ker]
  exact Submodule.eq_top_of_finrank_eq hdim

private def inclusionMatrix (n j k : ℕ) :
    Matrix {s : Finset (Fin n) // s.card = j} {s : Finset (Fin n) // s.card = k} ℝ :=
  Matrix.of fun S A ↦ if S.1 ⊆ A.1 then 1 else 0

private lemma inclusionMatrix_self (n k : ℕ) :
    inclusionMatrix n k k = 1 := by
  ext S A
  simp only [inclusionMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hSA : S = A
  · subst hSA
    simp
  · have hnsub : ¬ S.1 ⊆ A.1 := fun hsub ↦
      hSA (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [A.2, S.2])))
    simp [hSA, hnsub]

private lemma inclusionMatrix_comp {n r j k : ℕ} (hrj : r ≤ j) (_hjk : j ≤ k) :
    inclusionMatrix n r j * inclusionMatrix n j k =
      ((k - r).choose (j - r) : ℝ) • inclusionMatrix n r k := by
  ext R A
  simp only [Matrix.mul_apply, inclusionMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hRA : R.1 ⊆ A.1
  · simp only [hRA, ↓reduceIte, mul_one]
    have hsum : (∑ S : {s : Finset (Fin n) // s.card = j},
        (if R.1 ⊆ S.1 then (1 : ℝ) else 0) * (if S.1 ⊆ A.1 then 1 else 0)) =
        ((Finset.univ.filter fun S : {s : Finset (Fin n) // s.card = j} ↦
          R.1 ⊆ S.1 ∧ S.1 ⊆ A.1).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases h1 : R.1 ⊆ S.1 <;> by_cases h2 : S.1 ⊆ A.1 <;> simp [h1, h2]
    rw [hsum]
    congr 1
    have hcard_diff : (A.1 \ R.1).card = k - r := by
      rw [Finset.card_sdiff_of_subset hRA, A.2, R.2]
    rw [← hcard_diff, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun S _ ↦ S.1 \ R.1) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
      (fun T hT ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.sdiff_subset_sdiff hS.2 le_rfl, by
        rw [Finset.card_sdiff_of_subset hS.1, S.2, R.2]⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      apply Subtype.ext
      rw [← Finset.union_sdiff_of_subset hS₁.1, ← Finset.union_sdiff_of_subset hS₂.1, heq]
    · rw [Finset.mem_powersetCard] at hT
      have hdisj : Disjoint R.1 T :=
        Finset.disjoint_left.mpr fun x hxR hxT ↦ (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxR
      have hcard_u : (R.1 ∪ T).card = j := by
        rw [Finset.card_union_of_disjoint hdisj, R.2, hT.2]
        omega
      refine ⟨⟨R.1 ∪ T, hcard_u⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.subset_union_left,
          Finset.union_subset hRA (hT.1.trans Finset.sdiff_subset)⟩
      · exact Finset.union_sdiff_cancel_left hdisj
  · simp only [hRA, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hRS : R.1 ⊆ S.1
    · have hSA : ¬ S.1 ⊆ A.1 := fun h ↦ hRA (hRS.trans h)
      simp [hRS, hSA]
    · simp [hRS]

private noncomputable def harmonicKer (n : ℕ) :
    ∀ j : ℕ, Submodule ℝ ({s : Finset (Fin n) // s.card = j} → ℝ)
  | 0 => ⊤
  | m + 1 => LinearMap.ker (inclusionMatrix n m (m + 1)).mulVecLin

/-- The $j$-th harmonic eigenspace $V_j \subseteq \mathbb{R}^{\binom{[n]}{k}}$ of the Johnson
association scheme (`main.tex:589`), defined as the transpose-inclusion lift of the $j$-th harmonic
kernel. -/
noncomputable def johnsonEigenspace (n k j : ℕ) :
    Submodule ℝ ({s : Finset (Fin n) // s.card = k} → ℝ) :=
  Submodule.map (inclusionMatrix n j k)ᵀ.mulVecLin (harmonicKer n j)

private lemma range_inclusionTranspose_le_iSup_eigenspace {n k : ℕ} :
    ∀ j ≤ k,
      LinearMap.range (inclusionMatrix n j k)ᵀ.mulVecLin ≤
        ⨆ r ∈ Finset.range (j + 1), johnsonEigenspace n k r
  | 0, _ => by
    intro v hv
    refine le_biSup (johnsonEigenspace n k) (Finset.mem_range.mpr Nat.one_pos) ?_
    dsimp only [johnsonEigenspace, harmonicKer]
    rwa [Submodule.map_top]
  | m + 1, hm1 => by
    intro v hv
    rcases LinearMap.mem_range.mp hv with ⟨f, rfl⟩
    have htop := range_transpose_sup_ker_eq_top (inclusionMatrix n m (m + 1))
    have hf : f ∈ LinearMap.range (inclusionMatrix n m (m + 1))ᵀ.mulVecLin ⊔
        LinearMap.ker (inclusionMatrix n m (m + 1)).mulVecLin := by
      rw [htop]
      trivial
    rcases Submodule.mem_sup.mp hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    rw [map_add]
    refine add_mem ?_ ?_
    · rcases LinearMap.mem_range.mp hf₁ with ⟨h, rfl⟩
      have hmul : (inclusionMatrix n (m + 1) k)ᵀ.mulVecLin
          ((inclusionMatrix n m (m + 1))ᵀ.mulVecLin h) =
          (((k - m).choose 1 : ℕ) : ℝ) • ((inclusionMatrix n m k)ᵀ.mulVecLin h) := by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
        have hcomp := inclusionMatrix_comp (n := n) (r := m) (j := m + 1) (k := k)
          (Nat.le_succ m) hm1
        have hsub : m + 1 - m = 1 := by omega
        rw [hsub] at hcomp
        rw [hcomp, Matrix.transpose_smul, Matrix.smul_mulVec]
      rw [hmul]
      refine Submodule.smul_mem _ _ ?_
      have hmem_m : (inclusionMatrix n m k)ᵀ.mulVecLin h ∈
          ⨆ r ∈ Finset.range (m + 1), johnsonEigenspace n k r :=
        range_inclusionTranspose_le_iSup_eigenspace m (by omega) ⟨h, rfl⟩
      have hmono : (⨆ r ∈ Finset.range (m + 1), johnsonEigenspace n k r) ≤
          ⨆ r ∈ Finset.range (m + 2), johnsonEigenspace n k r :=
        biSup_mono fun r hr ↦ Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hr))
      exact hmono hmem_m
    · have hmem2 : (inclusionMatrix n (m + 1) k)ᵀ.mulVecLin f₂ ∈
          johnsonEigenspace n k (m + 1) := ⟨f₂, hf₂, rfl⟩
      exact le_biSup (johnsonEigenspace n k) (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1))) hmem2

/-- The harmonic subspaces `johnsonEigenspace n k 0, …, johnsonEigenspace n k k` span the entire
real vertex space `{s : Finset (Fin n) // s.card = k} → ℝ` (`main.tex:589`). -/
theorem iSup_johnsonEigenspace_eq_top (n k : ℕ) :
    (⨆ r ∈ Finset.range (k + 1), johnsonEigenspace n k r) = ⊤ := by
  rw [eq_top_iff]
  have hle := range_inclusionTranspose_le_iSup_eigenspace (n := n) (k := k) k le_rfl
  rw [inclusionMatrix_self, Matrix.transpose_one] at hle
  intro v _
  exact hle ⟨v, by simp⟩

/-- The all-ones vector belongs to the $0$-th harmonic eigenspace `johnsonEigenspace n k 0`
(`main.tex:589`). -/
theorem mem_johnsonEigenspace_zero_const_one (n k : ℕ) :
    (fun _ : {s : Finset (Fin n) // s.card = k} ↦ (1 : ℝ)) ∈ johnsonEigenspace n k 0 := by
  refine ⟨fun _ ↦ 1, trivial, ?_⟩
  ext A
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    inclusionMatrix, Matrix.of_apply, mul_one]
  have huniq : (Finset.univ : Finset {s : Finset (Fin n) // s.card = 0}) = {⟨∅, rfl⟩} := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.card_eq_zero.mp S.2)
  rw [huniq, Finset.sum_singleton]
  simp

/-- Whenever `j ≤ k` and `k + j ≤ n`, `johnsonEigenspace n k j` contains a nonzero vector. -/
theorem exists_ne_zero_mem_johnsonEigenspace {n k j : ℕ} (hjk : j ≤ k) (hkj : k + j ≤ n) :
    ∃ v ∈ johnsonEigenspace n k j, v ≠ 0 := by
  have h2j : 2 * j ≤ n := by omega
  let a : Fin j ↪ Fin n :=
    ⟨fun r ↦ ⟨2 * r.val, by omega⟩, fun r₁ r₂ h ↦ Fin.ext (by
      have hv : 2 * r₁.val = 2 * r₂.val := congrArg Fin.val h
      omega)⟩
  let b : Fin j ↪ Fin n :=
    ⟨fun r ↦ ⟨2 * r.val + 1, by omega⟩, fun r₁ r₂ h ↦ Fin.ext (by
      have hv : 2 * r₁.val + 1 = 2 * r₂.val + 1 := congrArg Fin.val h
      omega)⟩
  have hab_ne : ∀ r₁ r₂ : Fin j, a r₁ ≠ b r₂ := fun r₁ r₂ h ↦ by
    have hv : 2 * r₁.val = 2 * r₂.val + 1 := congrArg Fin.val h
    omega
  let pairSet (r : Fin j) : Finset (Fin n) := {a r, b r}
  have hpair_disj : Pairwise fun r₁ r₂ : Fin j ↦ Disjoint (pairSet r₁) (pairSet r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hne (a.injective h)
    · exact hab_ne r₁ r₂ h
    · exact hab_ne r₂ r₁ h.symm
    · exact hne (b.injective h)
  let valid (S : Finset (Fin n)) : Prop := ∀ r : Fin j, (S ∩ pairSet r).card = 1
  let g : {s : Finset (Fin n) // s.card = j} → ℝ := fun S ↦
    if valid S.1 then (-1 : ℝ) ^ (Finset.univ.filter fun r : Fin j ↦ b r ∈ S.1).card else 0
  have hg_ker : g ∈ harmonicKer n j := by
    cases j with
    | zero =>
      dsimp only [harmonicKer]
      trivial
    | succ m =>
      rw [harmonicKer, LinearMap.mem_ker]
      ext T
      simp only [Pi.zero_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, inclusionMatrix,
        Matrix.of_apply]
      by_cases hex : ∃ S : {s : Finset (Fin n) // s.card = m + 1}, T.1 ⊆ S.1 ∧ valid S.1
      · rcases hex with ⟨S₀, hTS₀, hval₀⟩
        have hS₀_sub : S₀.1 ⊆ Finset.univ.biUnion pairSet := by
          have hcard_inter : (S₀.1 ∩ Finset.univ.biUnion pairSet).card = m + 1 := by
            rw [Finset.inter_biUnion, Finset.card_biUnion]
            · have h1 : ∀ r ∈ (Finset.univ : Finset (Fin (m + 1))),
                  (S₀.1 ∩ pairSet r).card = 1 := fun r _ ↦ hval₀ r
              rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
            · intro r₁ _ r₂ _ hne
              exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
                (hpair_disj hne)
          have hsum_sdiff := Finset.card_sdiff_add_card_inter S₀.1 (Finset.univ.biUnion pairSet)
          rw [hcard_inter, S₀.2] at hsum_sdiff
          have hsdiff0 : (S₀.1 \ Finset.univ.biUnion pairSet).card = 0 := by omega
          exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hsdiff0)
        have hdiff1 : (S₀.1 \ T.1).card = 1 := by
          rw [Finset.card_sdiff_of_subset hTS₀, S₀.2, T.2]
          omega
        obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hdiff1
        have hx₀_mem : x₀ ∈ S₀.1 \ T.1 := hx₀_eq ▸ Finset.mem_singleton_self x₀
        obtain ⟨r₀, -, hxr₀⟩ := Finset.mem_biUnion.mp
          (hS₀_sub (Finset.mem_sdiff.mp hx₀_mem).1)
        have hS₀_ins : S₀.1 = insert x₀ T.1 := by
          ext z
          simp only [Finset.mem_insert]
          refine ⟨fun hzS ↦ ?_, ?_⟩
          · by_cases hzT : z ∈ T.1
            · exact Or.inr hzT
            · have hz_diff : z ∈ S₀.1 \ T.1 := Finset.mem_sdiff.mpr ⟨hzS, hzT⟩
              rw [hx₀_eq, Finset.mem_singleton] at hz_diff
              exact Or.inl hz_diff
          · rintro (rfl | hzT)
            · exact (Finset.mem_sdiff.mp hx₀_mem).1
            · exact hTS₀ hzT
        have hT_r₀_empty : T.1 ∩ pairSet r₀ = ∅ := by
          have h1 := hval₀ r₀
          have hx₀_inter : x₀ ∈ S₀.1 ∩ pairSet r₀ :=
            Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx₀_mem).1, hxr₀⟩
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
          rw [hy, Finset.mem_singleton] at hx₀_inter
          subst hx₀_inter
          ext z
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hzT hzr₀
          have hzS : z ∈ S₀.1 ∩ pairSet r₀ := Finset.mem_inter.mpr ⟨hTS₀ hzT, hzr₀⟩
          rw [hy, Finset.mem_singleton] at hzS
          subst hzS
          exact (Finset.mem_sdiff.mp hx₀_mem).2 hzT
        have hT_other : ∀ r : Fin (m + 1), r ≠ r₀ → (T.1 ∩ pairSet r).card = 1 := by
          intro r hr
          have hnot : x₀ ∉ pairSet r :=
            Finset.disjoint_left.mp (hpair_disj hr.symm) hxr₀
          have heq_inter : T.1 ∩ pairSet r = S₀.1 ∩ pairSet r := by
            ext z
            simp only [hS₀_ins, Finset.mem_inter, Finset.mem_insert]
            refine ⟨fun ⟨hzT, hzr⟩ ↦ ⟨Or.inr hzT, hzr⟩, ?_⟩
            rintro ⟨rfl | hzT, hzr⟩
            · exact (hnot hzr).elim
            · exact ⟨hzT, hzr⟩
          rw [heq_inter, hval₀ r]
        have ha_not_T : a r₀ ∉ T.1 := fun haT ↦ by
          have : a r₀ ∈ T.1 ∩ pairSet r₀ :=
            Finset.mem_inter.mpr ⟨haT, by simp [pairSet]⟩
          rw [hT_r₀_empty] at this
          exact Finset.notMem_empty _ this
        have hb_not_T : b r₀ ∉ T.1 := fun hbT ↦ by
          have : b r₀ ∈ T.1 ∩ pairSet r₀ :=
            Finset.mem_inter.mpr ⟨hbT, by simp [pairSet]⟩
          rw [hT_r₀_empty] at this
          exact Finset.notMem_empty _ this
        let Sa : {s : Finset (Fin n) // s.card = m + 1} :=
          ⟨insert (a r₀) T.1, by rw [Finset.card_insert_of_notMem ha_not_T, T.2]⟩
        let Sb : {s : Finset (Fin n) // s.card = m + 1} :=
          ⟨insert (b r₀) T.1, by rw [Finset.card_insert_of_notMem hb_not_T, T.2]⟩
        have hSa_ne_Sb : Sa ≠ Sb := fun h ↦ by
          have hmem : a r₀ ∈ Sb.1 := h ▸ Finset.mem_insert_self (a r₀) T.1
          rcases Finset.mem_insert.mp hmem with hab | haT
          · exact hab_ne r₀ r₀ hab
          · exact ha_not_T haT
        have honly : ∀ S : {s : Finset (Fin n) // s.card = m + 1},
            T.1 ⊆ S.1 ∧ valid S.1 ↔ S = Sa ∨ S = Sb := by
          intro S
          refine ⟨fun ⟨hTS, hval⟩ ↦ ?_, ?_⟩
          · obtain ⟨y, hy_mem⟩ := Finset.card_eq_one.mp (hval r₀)
            have hy_in : y ∈ S.1 ∩ pairSet r₀ := hy_mem ▸ Finset.mem_singleton_self y
            rcases Finset.mem_inter.mp hy_in with ⟨hyS, hyr₀⟩
            have hy_not_T : y ∉ T.1 := fun hyT ↦ by
              have : y ∈ T.1 ∩ pairSet r₀ := Finset.mem_inter.mpr ⟨hyT, hyr₀⟩
              rw [hT_r₀_empty] at this
              exact Finset.notMem_empty _ this
            have hS_eq : S.1 = insert y T.1 :=
              (Finset.eq_of_subset_of_card_le
                (Finset.insert_subset_iff.mpr ⟨hyS, hTS⟩)
                (by rw [S.2, Finset.card_insert_of_notMem hy_not_T, T.2])).symm
            simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hyr₀
            rcases hyr₀ with rfl | rfl
            · exact Or.inl (Subtype.ext hS_eq)
            · exact Or.inr (Subtype.ext hS_eq)
          · rintro (rfl | rfl)
            · refine ⟨Finset.subset_insert _ _, fun r ↦ ?_⟩
              by_cases hr : r = r₀
              · subst hr
                have heq : Sa.1 ∩ pairSet r = {a r} := by
                  ext z
                  simp only [Sa, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  refine ⟨?_, fun hza ↦ by subst hza; simp [pairSet]⟩
                  rintro ⟨rfl | hzT, hzr⟩
                  · rfl
                  · exfalso
                    have : z ∈ T.1 ∩ pairSet r := Finset.mem_inter.mpr ⟨hzT, hzr⟩
                    rw [hT_r₀_empty] at this
                    exact Finset.notMem_empty _ this
                rw [heq, Finset.card_singleton]
              · have hnot : a r₀ ∉ pairSet r :=
                  Finset.disjoint_left.mp (hpair_disj (Ne.symm hr)) (by simp [pairSet])
                have heq : Sa.1 ∩ pairSet r = T.1 ∩ pairSet r := by
                  ext z
                  simp only [Sa, Finset.mem_inter, Finset.mem_insert]
                  refine ⟨?_, fun ⟨hzT, hzr⟩ ↦ ⟨Or.inr hzT, hzr⟩⟩
                  rintro ⟨rfl | hzT, hzr⟩
                  · exact (hnot hzr).elim
                  · exact ⟨hzT, hzr⟩
                rw [heq, hT_other r hr]
            · refine ⟨Finset.subset_insert _ _, fun r ↦ ?_⟩
              by_cases hr : r = r₀
              · subst hr
                have heq : Sb.1 ∩ pairSet r = {b r} := by
                  ext z
                  simp only [Sb, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  refine ⟨?_, fun hzb ↦ by subst hzb; simp [pairSet]⟩
                  rintro ⟨rfl | hzT, hzr⟩
                  · rfl
                  · exfalso
                    have : z ∈ T.1 ∩ pairSet r := Finset.mem_inter.mpr ⟨hzT, hzr⟩
                    rw [hT_r₀_empty] at this
                    exact Finset.notMem_empty _ this
                rw [heq, Finset.card_singleton]
              · have hnot : b r₀ ∉ pairSet r :=
                  Finset.disjoint_left.mp (hpair_disj (Ne.symm hr)) (by simp [pairSet])
                have heq : Sb.1 ∩ pairSet r = T.1 ∩ pairSet r := by
                  ext z
                  simp only [Sb, Finset.mem_inter, Finset.mem_insert]
                  refine ⟨?_, fun ⟨hzT, hzr⟩ ↦ ⟨Or.inr hzT, hzr⟩⟩
                  rintro ⟨rfl | hzT, hzr⟩
                  · exact (hnot hzr).elim
                  · exact ⟨hzT, hzr⟩
                rw [heq, hT_other r hr]
        have hsub_sum : (∑ S : {s : Finset (Fin n) // s.card = m + 1},
            (if T.1 ⊆ S.1 then (1 : ℝ) else 0) * g S) =
            ∑ S ∈ ({Sa, Sb} : Finset {s : Finset (Fin n) // s.card = m + 1}),
              (if T.1 ⊆ S.1 then (1 : ℝ) else 0) * g S := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hnot ↦ ?_).symm
          rw [Finset.mem_insert, Finset.mem_singleton, ← honly S] at hnot
          by_cases hTS : T.1 ⊆ S.1
          · have hnv : ¬ valid S.1 := fun hv ↦ hnot ⟨hTS, hv⟩
            simp [g, hTS, hnv]
          · simp [hTS]
        rw [hsub_sum, Finset.sum_pair hSa_ne_Sb]
        have hSa_valid : valid Sa.1 := ((honly Sa).mpr (Or.inl rfl)).2
        have hSb_valid : valid Sb.1 := ((honly Sb).mpr (Or.inr rfl)).2
        have hSa_sub : T.1 ⊆ Sa.1 := Finset.subset_insert _ _
        have hSb_sub : T.1 ⊆ Sb.1 := Finset.subset_insert _ _
        have hfilt_eq : (Finset.univ.filter fun r : Fin (m + 1) ↦ b r ∈ Sb.1) =
            insert r₀ (Finset.univ.filter fun r : Fin (m + 1) ↦ b r ∈ Sa.1) := by
          ext r
          simp only [Sa, Sb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          refine ⟨?_, ?_⟩
          · rintro (hbr | hbT)
            · exact Or.inl (b.injective hbr)
            · exact Or.inr (Or.inr hbT)
          · rintro (rfl | hab | hbT)
            · exact Or.inl rfl
            · exact (hab_ne r₀ r hab.symm).elim
            · exact Or.inr hbT
        have hr₀_not_Sa : r₀ ∉ Finset.univ.filter (fun r : Fin (m + 1) ↦ b r ∈ Sa.1) := by
          simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          rintro (hba | hbT)
          · exact hab_ne r₀ r₀ hba.symm
          · exact hb_not_T hbT
        simp only [hSa_sub, hSb_sub, ↓reduceIte, one_mul, g, hSa_valid, hSb_valid, hfilt_eq,
          Finset.card_insert_of_notMem hr₀_not_Sa, pow_succ]
        ring
      · refine Finset.sum_eq_zero fun S _ ↦ ?_
        by_cases hTS : T.1 ⊆ S.1
        · have hnv : ¬ valid S.1 := fun hv ↦ hex ⟨S, hTS, hv⟩
          simp [g, hTS, hnv]
        · simp [hTS]
  refine ⟨(inclusionMatrix n j k)ᵀ.mulVecLin g, ⟨g, hg_ker, rfl⟩, ?_⟩
  let Abase : Finset (Fin n) := Finset.univ.map a
  let Bset : Finset (Fin n) := Finset.univ.map b
  have hdisj_AB : Disjoint Abase Bset := by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    rcases Finset.mem_map.mp hxa with ⟨r₁, -, rfl⟩
    rcases Finset.mem_map.mp hxb with ⟨r₂, -, h⟩
    exact hab_ne r₁ r₂ h.symm
  let U : Finset (Fin n) := (Finset.univ \ Bset) \ Abase
  have hU_card : k - j ≤ U.card := by
    have hB_sub : Bset ⊆ Finset.univ := Finset.subset_univ _
    have hA_sub : Abase ⊆ Finset.univ \ Bset := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj_AB hx⟩
    rw [Finset.card_sdiff_of_subset hA_sub, Finset.card_sdiff_of_subset hB_sub]
    simp only [Abase, Bset, Finset.card_map, Finset.card_fin]
    omega
  obtain ⟨C, hCU, hC_card⟩ := U.exists_subset_card_eq hU_card
  have hdisj_AC : Disjoint Abase C :=
    Finset.disjoint_left.mpr fun x hxA hxC ↦ (Finset.mem_sdiff.mp (hCU hxC)).2 hxA
  have hA₀_card : (Abase ∪ C).card = k := by
    rw [Finset.card_union_of_disjoint hdisj_AC, Finset.card_map, Finset.card_fin, hC_card]
    omega
  let A₀ : {s : Finset (Fin n) // s.card = k} := ⟨Abase ∪ C, hA₀_card⟩
  have hb_not_A₀ : ∀ r : Fin j, b r ∉ A₀.1 := by
    intro r hmem
    rcases Finset.mem_union.mp hmem with hxA | hxC
    · exact Finset.disjoint_right.mp hdisj_AB (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩) hxA
    · have hxU := hCU hxC
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxU).1).2
        (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩)
  let S_base : {s : Finset (Fin n) // s.card = j} := ⟨Abase, by simp [Abase]⟩
  have heval : ((inclusionMatrix n j k)ᵀ.mulVecLin g) A₀ = 1 := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      inclusionMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single S_base]
    · have hsub : S_base.1 ⊆ A₀.1 := Finset.subset_union_left
      have hval_base : valid S_base.1 := by
        intro r
        have heq : S_base.1 ∩ pairSet r = {a r} := by
          ext x
          simp only [S_base, Abase, pairSet, Finset.mem_inter, Finset.mem_map, Finset.mem_univ,
            true_and, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨?_, fun hxa ↦ ⟨⟨r, hxa.symm⟩, Or.inl hxa⟩⟩
          rintro ⟨⟨r', rfl⟩, hxa | hxb⟩
          · exact hxa
          · exact (hab_ne r' r hxb).elim
        rw [heq, Finset.card_singleton]
      have hfilt_empty : (Finset.univ.filter fun r : Fin j ↦ b r ∈ S_base.1) = ∅ := by
        ext r
        simp only [S_base, Abase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.notMem_empty, iff_false, not_exists]
        exact fun r' h ↦ hab_ne r' r h
      simp [hsub, g, hval_base, hfilt_empty]
    · intro S _ hne
      by_cases hSA : S.1 ⊆ A₀.1
      · have hnv : ¬ valid S.1 := by
          intro hv
          apply hne
          apply Subtype.ext
          refine (Finset.eq_of_subset_of_card_le ?_ (by rw [S.2, S_base.2])).symm
          intro x hx
          rcases Finset.mem_map.mp hx with ⟨r, -, rfl⟩
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (hv r)
          have hy_mem : y ∈ S.1 ∩ pairSet r := hy_eq ▸ Finset.mem_singleton_self y
          rcases Finset.mem_inter.mp hy_mem with ⟨hyS, hyr⟩
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hyr
          rcases hyr with rfl | rfl
          · exact hyS
          · exact (hb_not_A₀ r (hSA hyS)).elim
        simp [hSA, g, hnv]
      · simp [hSA]
    · simp
  intro h0
  have := congr_fun h0 A₀
  rw [heval] at this
  norm_num at this

private lemma card_extensions_at_johnson_dist {n k j i : ℕ} (hi : i ≤ k) (_hk : k ≤ n)
    (A : {s : Finset (Fin n) // s.card = k}) (S : {s : Finset (Fin n) // s.card = j})
    (hj : j ≤ k) :
    (Finset.univ.filter fun B : {s : Finset (Fin n) // s.card = k} ↦
      S.1 ⊆ B.1 ∧ (A.1 ∩ B.1).card = k - i).card =
      if (S.1 \ A.1).card ≤ i then
        ((k - j + (S.1 \ A.1).card).choose i) *
          ((n - k - (S.1 \ A.1).card).choose (i - (S.1 \ A.1).card))
      else 0 := by
  set u := (S.1 \ A.1).card
  have hu_le_j : u ≤ j := (Finset.card_le_card Finset.sdiff_subset).trans_eq S.2
  have hinter_SA : (S.1 ∩ A.1).card = j - u := by
    have h := Finset.card_sdiff_add_card_inter S.1 A.1
    rw [S.2] at h
    omega
  by_cases hui : u ≤ i
  · simp only [hui, ↓reduceIte]
    by_cases hij : j - u ≤ k - i
    · have hA_diff_card : (A.1 \ (S.1 ∩ A.1)).card = k - j + u := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, A.2, hinter_SA]
        omega
      have hAc_diff_card : (A.1ᶜ \ (S.1 \ A.1)).card = n - k - u := by
        have hsub : S.1 \ A.1 ⊆ A.1ᶜ := fun x hx ↦
          Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_compl, Fintype.card_fin, A.2]
      have hsymm : (k - j + u).choose i = (k - j + u).choose ((k - i) - (j - u)) := by
        have heq : (k - i) - (j - u) = (k - j + u) - i := by omega
        rw [heq, Nat.choose_symm (by omega)]
      rw [hsymm, ← hA_diff_card, ← hAc_diff_card, ← Finset.card_powersetCard,
        ← Finset.card_powersetCard, ← Finset.card_product]
      refine Finset.card_bij
        (fun B _ ↦ ((B.1 ∩ A.1) \ (S.1 ∩ A.1), (B.1 \ A.1) \ (S.1 \ A.1)))
        (fun B hB ↦ ?_) (fun B₁ hB₁ B₂ hB₂ heq ↦ ?_) (fun ⟨C₁, C₂⟩ hC ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        have hsub1 : S.1 ∩ A.1 ⊆ B.1 ∩ A.1 := Finset.inter_subset_inter_right hB.1
        have hsub2 : S.1 \ A.1 ⊆ B.1 \ A.1 := Finset.sdiff_subset_sdiff hB.1 le_rfl
        have hB_diff_card : (B.1 \ A.1).card = i := by
          have h := Finset.card_sdiff_add_card_inter B.1 A.1
          rw [B.2, Finset.inter_comm B.1 A.1, hB.2] at h
          omega
        refine ⟨⟨Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl, ?_⟩, ⟨?_, ?_⟩⟩
        · rw [Finset.card_sdiff_of_subset hsub1, Finset.inter_comm B.1 A.1, hB.2, hinter_SA]
        · intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxBA, hxSA⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (Finset.mem_sdiff.mp hxBA).2, hxSA⟩
        · rw [Finset.card_sdiff_of_subset hsub2, hB_diff_card]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB₁ hB₂
        rcases Prod.mk.inj heq with ⟨heq1, heq2⟩
        have h1 : B₁.1 ∩ A.1 = B₂.1 ∩ A.1 := by
          rw [← Finset.union_sdiff_of_subset (Finset.inter_subset_inter_right hB₁.1),
            ← Finset.union_sdiff_of_subset (Finset.inter_subset_inter_right hB₂.1), heq1]
        have h2 : B₁.1 \ A.1 = B₂.1 \ A.1 := by
          rw [← Finset.union_sdiff_of_subset (Finset.sdiff_subset_sdiff hB₁.1 le_rfl),
            ← Finset.union_sdiff_of_subset (Finset.sdiff_subset_sdiff hB₂.1 le_rfl), heq2]
        apply Subtype.ext
        ext x
        have h1x := Finset.ext_iff.mp h1 x
        have h2x := Finset.ext_iff.mp h2 x
        simp only [Finset.mem_inter, Finset.mem_sdiff] at h1x h2x
        by_cases hxA : x ∈ A.1 <;> tauto
      · rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hC
        rcases hC with ⟨⟨hC₁_sub, hC₁_card⟩, ⟨hC₂_sub, hC₂_card⟩⟩
        let B₁ := (S.1 ∩ A.1) ∪ C₁
        let B₂ := (S.1 \ A.1) ∪ C₂
        have hdisj1 : Disjoint (S.1 ∩ A.1) C₁ :=
          Finset.disjoint_left.mpr fun x hxS hxC ↦ (Finset.mem_sdiff.mp (hC₁_sub hxC)).2 hxS
        have hdisj2 : Disjoint (S.1 \ A.1) C₂ :=
          Finset.disjoint_left.mpr fun x hxS hxC ↦ (Finset.mem_sdiff.mp (hC₂_sub hxC)).2 hxS
        have hB₁_sub_A : B₁ ⊆ A.1 :=
          Finset.union_subset Finset.inter_subset_right (hC₁_sub.trans Finset.sdiff_subset)
        have hB₂_sub_Ac : B₂ ⊆ A.1ᶜ :=
          Finset.union_subset (fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2)
            (hC₂_sub.trans Finset.sdiff_subset)
        have hdisj_B : Disjoint B₁ B₂ :=
          Disjoint.mono hB₁_sub_A hB₂_sub_Ac disjoint_compl_right
        have hB₁_card : B₁.card = k - i := by
          dsimp only [B₁]
          rw [Finset.card_union_of_disjoint hdisj1, hinter_SA, hC₁_card]
          omega
        have hB₂_card : B₂.card = i := by
          dsimp only [B₂]
          rw [Finset.card_union_of_disjoint hdisj2, hC₂_card]
          omega
        let B : {s : Finset (Fin n) // s.card = k} :=
          ⟨B₁ ∪ B₂, by rw [Finset.card_union_of_disjoint hdisj_B, hB₁_card, hB₂_card]; omega⟩
        have hAB : A.1 ∩ B.1 = B₁ := by
          ext x
          simp only [B, Finset.mem_inter, Finset.mem_union]
          refine ⟨?_, fun hx ↦ ⟨hB₁_sub_A hx, Or.inl hx⟩⟩
          rintro ⟨hxA, hx₁ | hx₂⟩
          · exact hx₁
          · exact (Finset.mem_compl.mp (hB₂_sub_Ac hx₂) hxA).elim
        have hB_sdiff : B.1 \ A.1 = B₂ := by
          ext x
          simp only [B, Finset.mem_sdiff, Finset.mem_union]
          refine ⟨?_, fun hx ↦ ⟨Or.inr hx, Finset.mem_compl.mp (hB₂_sub_Ac hx)⟩⟩
          rintro ⟨hx₁ | hx₂, hxnotA⟩
          · exact (hxnotA (hB₁_sub_A hx₁)).elim
          · exact hx₂
        refine ⟨B, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hAB, hB₁_card, and_true]
          intro x hxS
          by_cases hxA : x ∈ A.1
          · exact Finset.subset_union_left
              (Finset.subset_union_left (Finset.mem_inter.mpr ⟨hxS, hxA⟩))
          · exact Finset.subset_union_right
              (Finset.subset_union_left (Finset.mem_sdiff.mpr ⟨hxS, hxA⟩))
        · rw [Finset.inter_comm B.1 A.1, hAB, hB_sdiff]
          exact Prod.ext (Finset.union_sdiff_cancel_left hdisj1)
            (Finset.union_sdiff_cancel_left hdisj2)
    · have hchoose0 : (k - j + u).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hchoose0, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro B _ ⟨hSB, hAB⟩
      have hle : (S.1 ∩ A.1).card ≤ (A.1 ∩ B.1).card := by
        rw [Finset.inter_comm A.1 B.1]
        exact Finset.card_le_card (Finset.inter_subset_inter_right hSB)
      rw [hinter_SA, hAB] at hle
      omega
  · simp only [hui, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B _ ⟨hSB, hAB⟩
    have hB_diff : (B.1 \ A.1).card = i := by
      have h := Finset.card_sdiff_add_card_inter B.1 A.1
      rw [B.2, Finset.inter_comm B.1 A.1, hAB] at h
      omega
    have hle : u ≤ i := by
      rw [← hB_diff]
      exact Finset.card_le_card (Finset.sdiff_subset_sdiff hSB le_rfl)
    exact hui hle

private lemma harmonicKer_layer_sum {n k j : ℕ} (g : {s : Finset (Fin n) // s.card = j} → ℝ)
    (hg : g ∈ harmonicKer n j) (A : {s : Finset (Fin n) // s.card = k}) :
    ∀ u ≤ j,
      (∑ S ∈ Finset.univ.filter (fun S : {s : Finset (Fin n) // s.card = j} ↦
        (S.1 \ A.1).card = u), g S) =
        (-1 : ℝ) ^ u * (j.choose u : ℝ) * (((inclusionMatrix n j k)ᵀ.mulVecLin g) A)
  | 0, _ => by
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, inclusionMatrix, Matrix.of_apply]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hSA : S.1 ⊆ A.1
    · have hc0 : (S.1 \ A.1).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hSA)
      simp [hSA, hc0]
    · have hc_ne : (S.1 \ A.1).card ≠ 0 := by
        rw [ne_eq, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
        exact hSA
      simp [hSA, hc_ne]
  | u + 1, hu1 => by
    cases j with
    | zero => omega
    | succ m =>
      have hg_ker : (inclusionMatrix n m (m + 1)).mulVecLin g = 0 := LinearMap.mem_ker.mp hg
      have hdouble_zero : (∑ T ∈ Finset.univ.filter
          (fun T : {t : Finset (Fin n) // t.card = m} ↦ (T.1 \ A.1).card = u),
          ∑ S : {s : Finset (Fin n) // s.card = m + 1},
            (if T.1 ⊆ S.1 then (1 : ℝ) else 0) * g S) = 0 := by
        refine Finset.sum_eq_zero fun T _ ↦ ?_
        have hT := congr_fun hg_ker T
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, inclusionMatrix] using hT
      rw [Finset.sum_comm] at hdouble_zero
      have hcount_T : ∀ S : {s : Finset (Fin n) // s.card = m + 1},
          (Finset.univ.filter fun T : {t : Finset (Fin n) // t.card = m} ↦
            (T.1 \ A.1).card = u ∧ T.1 ⊆ S.1).card =
            if (S.1 \ A.1).card = u then m + 1 - u
            else if (S.1 \ A.1).card = u + 1 then u + 1
            else 0 := by
        intro S
        have hbij : (Finset.univ.filter fun T : {t : Finset (Fin n) // t.card = m} ↦
            (T.1 \ A.1).card = u ∧ T.1 ⊆ S.1).card =
            (S.1.filter fun x ↦ ((S.1.erase x) \ A.1).card = u).card := by
          refine Finset.card_bij
            (fun T hT ↦ ?_)
            (fun T hT ↦ ?_)
            (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_)
            (fun x hx ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
            have h1 : (S.1 \ T.1).card = 1 := by
              rw [Finset.card_sdiff_of_subset hT.2, S.2, T.2]
              omega
            exact (S.1 \ T.1).min' (Finset.card_pos.mp (by omega))
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
            have h1 : (S.1 \ T.1).card = 1 := by
              rw [Finset.card_sdiff_of_subset hT.2, S.2, T.2]
              omega
            set x₀ := (S.1 \ T.1).min' (Finset.card_pos.mp (by omega))
            have hx₀ : x₀ ∈ S.1 \ T.1 := Finset.min'_mem _ _
            have hsingle : S.1 \ T.1 = {x₀} := by
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
              have hxy : x₀ ∈ ({y} : Finset (Fin n)) := hy ▸ hx₀
              rw [Finset.mem_singleton] at hxy
              exact hxy ▸ hy
            have herase : S.1.erase x₀ = T.1 := by
              ext z
              simp only [Finset.mem_erase]
              refine ⟨fun ⟨hne, hzS⟩ ↦ ?_, fun hzT ↦
                ⟨fun hzx ↦ (Finset.mem_sdiff.mp hx₀).2 (hzx ▸ hzT), hT.2 hzT⟩⟩
              by_contra hzT
              have : z ∈ S.1 \ T.1 := Finset.mem_sdiff.mpr ⟨hzS, hzT⟩
              rw [hsingle, Finset.mem_singleton] at this
              exact hne this
            exact ⟨(Finset.mem_sdiff.mp hx₀).1, herase ▸ hT.1⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
            have h1 : (S.1 \ T₁.1).card = 1 := by
              rw [Finset.card_sdiff_of_subset hT₁.2, S.2, T₁.2]; omega
            have h2 : (S.1 \ T₂.1).card = 1 := by
              rw [Finset.card_sdiff_of_subset hT₂.2, S.2, T₂.2]; omega
            set x₁ := (S.1 \ T₁.1).min' (Finset.card_pos.mp (by omega))
            set x₂ := (S.1 \ T₂.1).min' (Finset.card_pos.mp (by omega))
            have hmem₁ : x₁ ∈ S.1 \ T₁.1 := Finset.min'_mem _ _
            have hmem₂ : x₂ ∈ S.1 \ T₂.1 := Finset.min'_mem _ _
            have hx₁ : S.1 \ T₁.1 = {x₁} := by
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
              have hxy : x₁ ∈ ({y} : Finset (Fin n)) := hy ▸ hmem₁
              rw [Finset.mem_singleton] at hxy
              exact hxy ▸ hy
            have hx₂ : S.1 \ T₂.1 = {x₂} := by
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h2
              have hxy : x₂ ∈ ({y} : Finset (Fin n)) := hy ▸ hmem₂
              rw [Finset.mem_singleton] at hxy
              exact hxy ▸ hy
            apply Subtype.ext
            ext z
            refine ⟨fun hz₁ ↦ ?_, fun hz₂ ↦ ?_⟩
            · by_contra hz₂
              have hz_diff₂ : z ∈ S.1 \ T₂.1 := Finset.mem_sdiff.mpr ⟨hT₁.2 hz₁, hz₂⟩
              rw [hx₂, Finset.mem_singleton, ← heq] at hz_diff₂
              exact (Finset.mem_sdiff.mp hmem₁).2 (hz_diff₂ ▸ hz₁)
            · by_contra hz₁
              have hz_diff₁ : z ∈ S.1 \ T₁.1 := Finset.mem_sdiff.mpr ⟨hT₂.2 hz₂, hz₁⟩
              rw [hx₁, Finset.mem_singleton, heq] at hz_diff₁
              exact (Finset.mem_sdiff.mp hmem₂).2 (hz_diff₁ ▸ hz₂)
          · rcases Finset.mem_filter.mp hx with ⟨hxS, hcard_e⟩
            have he_card : (S.1.erase x).card = m := by
              have h := Finset.card_erase_add_one hxS
              rw [S.2] at h
              omega
            refine ⟨⟨S.1.erase x, he_card⟩, ?_, ?_⟩
            · simp [hcard_e, Finset.erase_subset]
            · have hsdiff : S.1 \ (S.1.erase x) = {x} := by
                ext z
                simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
                exact ⟨fun ⟨hzS, hn⟩ ↦ by by_contra hzx; exact hn ⟨hzx, hzS⟩,
                  fun hzx ↦ by subst hzx; simp [hxS]⟩
              simp [hsdiff]
        rw [hbij]
        have herase_sdiff : ∀ x ∈ S.1,
            ((S.1.erase x) \ A.1).card =
              if x ∈ A.1 then (S.1 \ A.1).card else (S.1 \ A.1).card - 1 := by
          intro x hxS
          by_cases hxA : x ∈ A.1
          · simp only [hxA, ↓reduceIte]
            have heq : (S.1.erase x) \ A.1 = S.1 \ A.1 := by
              ext z
              simp only [Finset.mem_sdiff, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, hzS⟩, hzA⟩ ↦ ⟨hzS, hzA⟩,
                fun ⟨hzS, hzA⟩ ↦ ⟨⟨fun hzx ↦ hzA (hzx ▸ hxA), hzS⟩, hzA⟩⟩
            rw [heq]
          · simp only [hxA, ↓reduceIte]
            have heq : (S.1.erase x) \ A.1 = (S.1 \ A.1).erase x := by
              ext z
              simp only [Finset.mem_sdiff, Finset.mem_erase]
              tauto
            have hxSA : x ∈ S.1 \ A.1 := Finset.mem_sdiff.mpr ⟨hxS, hxA⟩
            have hc := Finset.card_erase_add_one hxSA
            rw [heq]
            omega
        by_cases hSu : (S.1 \ A.1).card = u
        · simp only [hSu, ↓reduceIte]
          have hfilt : (S.1.filter fun x ↦ ((S.1.erase x) \ A.1).card = u) = S.1 ∩ A.1 := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_inter]
            refine ⟨fun ⟨hxS, hc⟩ ↦ ⟨hxS, ?_⟩, fun ⟨hxS, hxA⟩ ↦ ⟨hxS, ?_⟩⟩
            · rw [herase_sdiff x hxS] at hc
              by_cases hxA : x ∈ A.1
              · exact hxA
              · simp only [hxA, ↓reduceIte, hSu] at hc
                exfalso
                have hxSA : x ∈ S.1 \ A.1 := Finset.mem_sdiff.mpr ⟨hxS, hxA⟩
                have hpos : 1 ≤ u := hSu ▸ Finset.card_pos.mpr ⟨x, hxSA⟩
                omega
            · rw [herase_sdiff x hxS]
              simp [hxA, hSu]
          have hcard_inter : (S.1 ∩ A.1).card = m + 1 - u := by
            have h := Finset.card_sdiff_add_card_inter S.1 A.1
            rw [S.2, hSu] at h
            omega
          rw [hfilt, hcard_inter]
        · simp only [hSu, ↓reduceIte]
          by_cases hSu1 : (S.1 \ A.1).card = u + 1
          · simp only [hSu1, ↓reduceIte]
            have hfilt : (S.1.filter fun x ↦ ((S.1.erase x) \ A.1).card = u) = S.1 \ A.1 := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_sdiff]
              refine ⟨fun ⟨hxS, hc⟩ ↦ ⟨hxS, fun hxA ↦ ?_⟩, fun ⟨hxS, hxA⟩ ↦ ⟨hxS, ?_⟩⟩
              · rw [herase_sdiff x hxS] at hc
                simp only [hxA, ↓reduceIte, hSu1] at hc
                omega
              · rw [herase_sdiff x hxS]
                simp [hxA, hSu1]
            rw [hfilt, hSu1]
          · simp only [hSu1, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hxS hc
            rw [herase_sdiff x hxS] at hc
            split_ifs at hc with hxA
            · exact hSu hc
            · have hxSA : x ∈ S.1 \ A.1 := Finset.mem_sdiff.mpr ⟨hxS, hxA⟩
              have hpos : 1 ≤ (S.1 \ A.1).card := Finset.card_pos.mpr ⟨x, hxSA⟩
              exact hSu1 (by omega)
      have hrel : (((m + 1 - u : ℕ) : ℝ) *
          ∑ S ∈ Finset.univ.filter (fun S : {s : Finset (Fin n) // s.card = m + 1} ↦
            (S.1 \ A.1).card = u), g S) +
          (((u + 1 : ℕ) : ℝ) *
          ∑ S ∈ Finset.univ.filter (fun S : {s : Finset (Fin n) // s.card = m + 1} ↦
            (S.1 \ A.1).card = u + 1), g S) = 0 := by
        rw [← hdouble_zero]
        have hs : ∀ S : {s : Finset (Fin n) // s.card = m + 1},
            (∑ T ∈ Finset.univ.filter
              (fun T : {t : Finset (Fin n) // t.card = m} ↦ (T.1 \ A.1).card = u),
              (if T.1 ⊆ S.1 then (1 : ℝ) else 0) * g S) =
            ((Finset.univ.filter fun T : {t : Finset (Fin n) // t.card = m} ↦
              (T.1 \ A.1).card = u ∧ T.1 ⊆ S.1).card : ℝ) * g S := by
          intro S
          rw [← Finset.sum_mul]
          congr 1
          rw [Finset.card_filter, Finset.sum_filter]
          push_cast
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          by_cases h1 : (T.1 \ A.1).card = u <;> by_cases h2 : T.1 ⊆ S.1 <;> simp [h1, h2]
        simp_rw [hs, hcount_T]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases h1 : (S.1 \ A.1).card = u
        · simp [h1]
        · by_cases h2 : (S.1 \ A.1).card = u + 1 <;> simp [h1, h2]
      have hih := harmonicKer_layer_sum g hg A u (by omega)
      rw [hih] at hrel
      have hu1_pos : ((u + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hchoose_step : ((u + 1 : ℕ) : ℝ) * ((m + 1).choose (u + 1) : ℝ) =
          ((m + 1 - u : ℕ) : ℝ) * ((m + 1).choose u : ℝ) := by
        have hc := Nat.choose_succ_right_eq (m + 1) u
        have hcast : (((u + 1) * (m + 1).choose (u + 1) : ℕ) : ℝ) =
            (((m + 1 - u) * (m + 1).choose u : ℕ) : ℝ) := by
          congr 1
          linarith
        simpa [Nat.cast_mul] using hcast
      apply mul_left_cancel₀ hu1_pos
      calc ((u + 1 : ℕ) : ℝ) *
            ∑ S ∈ Finset.univ.filter (fun S : {s : Finset (Fin n) // s.card = m + 1} ↦
              (S.1 \ A.1).card = u + 1), g S
          = -(((m + 1 - u : ℕ) : ℝ) *
              ((-1 : ℝ) ^ u * ((m + 1).choose u : ℝ) *
                (((inclusionMatrix n (m + 1) k)ᵀ.mulVecLin g) A))) := by linarith
        _ = (-1 : ℝ) ^ (u + 1) * (((m + 1 - u : ℕ) : ℝ) * ((m + 1).choose u : ℝ)) *
              (((inclusionMatrix n (m + 1) k)ᵀ.mulVecLin g) A) := by
            rw [pow_succ]
            ring
        _ = ((u + 1 : ℕ) : ℝ) *
              ((-1 : ℝ) ^ (u + 1) * ((m + 1).choose (u + 1) : ℝ) *
                (((inclusionMatrix n (m + 1) k)ᵀ.mulVecLin g) A)) := by
            rw [← hchoose_step]
            ring

private lemma chu_alternating_sum :
    ∀ (X M Y : ℕ), M ≤ Y → X ≤ Y →
      (∑ s ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ s * (X.choose s : ℝ) * ((Y - s).choose (M - s) : ℝ)) =
        ((Y - X).choose M : ℝ)
  | 0, M, Y, _, _ => by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro s _ hs0
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
      simp
    · simp
  | X + 1, 0, Y, _, _ => by
    simp
  | X + 1, m + 1, Y, hmY, hXY => by
    rw [Finset.sum_range_succ' _ (m + 1)]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    have hsplit : ∀ r ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (r + 1) * (((X + 1).choose (r + 1) : ℕ) : ℝ) *
          ((Y - (r + 1)).choose (m + 1 - (r + 1)) : ℝ) =
        (-1 : ℝ) ^ (r + 1) * (X.choose (r + 1) : ℝ) *
            ((Y - (r + 1)).choose (m + 1 - (r + 1)) : ℝ) -
          ((-1 : ℝ) ^ r * (X.choose r : ℝ) * (((Y - 1) - r).choose (m - r) : ℝ)) := by
      intro r _
      rw [Nat.choose_succ_succ X r, Nat.cast_add, Nat.add_sub_add_right,
        show Y - (r + 1) = Y - 1 - r by omega, pow_succ]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    have h1 : (∑ x ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (x + 1) * (X.choose (x + 1) : ℝ) *
          ((Y - (x + 1)).choose (m + 1 - (x + 1)) : ℝ)) +
        (Y.choose (m + 1) : ℝ) =
        ∑ s ∈ Finset.range (m + 2),
          (-1 : ℝ) ^ s * (X.choose s : ℝ) * ((Y - s).choose (m + 1 - s) : ℝ) := by
      rw [Finset.sum_range_succ' _ (m + 1)]
      simp
    rw [sub_add_eq_add_sub, h1, chu_alternating_sum X (m + 1) Y hmY (by omega),
      chu_alternating_sum X m (Y - 1) (by omega) (by omega)]
    have hYX : Y - X = (Y - (X + 1)) + 1 := by omega
    have hsub1 : Y - 1 - X = Y - (X + 1) := by omega
    rw [hYX, hsub1, Nat.choose_succ_succ (Y - (X + 1)) m, Nat.cast_add]
    ring

private lemma vandermonde_eberlein_identity {n k j i : ℕ} (hi : i ≤ k) (hjk : j ≤ k)
    (h2k : 2 * k ≤ n) :
    (∑ u ∈ Finset.range (i + 1),
      (-1 : ℝ) ^ u * (j.choose u : ℝ) * ((k - j + u).choose i : ℝ) *
        ((n - k - u).choose (i - u) : ℝ)) =
      eberleinPoly i (j : ℝ) n k := by
  rw [eberleinPoly_natCast_eq_sum_choose hjk (by omega) (by omega)]
  have hexp : ∀ u ∈ Finset.range (i + 1),
      ((k - j + u).choose i : ℝ) =
        ∑ t ∈ Finset.range (i + 1), ((k - j).choose (i - t) : ℝ) * (u.choose t : ℝ) := by
    intro u _
    rw [Nat.add_choose_eq (k - j) u i, Nat.cast_sum]
    refine Finset.sum_bij (fun pq _ ↦ pq.2)
      (fun pq hpq ↦ by
        have h := Finset.mem_antidiagonal.mp hpq
        exact Finset.mem_range.mpr (by omega))
      (fun pq₁ hpq₁ pq₂ hpq₂ h2 ↦ ?_)
      (fun t ht ↦ ⟨(i - t, t), Finset.mem_antidiagonal.mpr
        (Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))), rfl⟩)
      (fun pq hpq ↦ ?_)
    · have h1 := Finset.mem_antidiagonal.mp hpq₁
      have h2' := Finset.mem_antidiagonal.mp hpq₂
      exact Prod.ext (by omega) h2
    · have h := Finset.mem_antidiagonal.mp hpq
      rw [show pq.1 = i - pq.2 by omega, Nat.cast_mul]
  have hlhs : (∑ u ∈ Finset.range (i + 1),
      (-1 : ℝ) ^ u * (j.choose u : ℝ) * ((k - j + u).choose i : ℝ) *
        ((n - k - u).choose (i - u) : ℝ)) =
      ∑ t ∈ Finset.range (i + 1),
        ((k - j).choose (i - t) : ℝ) *
          (∑ u ∈ Finset.range (i + 1),
            (-1 : ℝ) ^ u * (j.choose u : ℝ) * (u.choose t : ℝ) *
              ((n - k - u).choose (i - u) : ℝ)) := by
    trans ∑ u ∈ Finset.range (i + 1), ∑ t ∈ Finset.range (i + 1),
        ((k - j).choose (i - t) : ℝ) *
          ((-1 : ℝ) ^ u * (j.choose u : ℝ) * (u.choose t : ℝ) *
            ((n - k - u).choose (i - u) : ℝ))
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hexp u hu, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hlhs]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hti : t ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  by_cases htj : t ≤ j
  · have hshift : (∑ u ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ u * (j.choose u : ℝ) * (u.choose t : ℝ) *
          ((n - k - u).choose (i - u) : ℝ)) =
        (-1 : ℝ) ^ t * (j.choose t : ℝ) *
          ∑ s ∈ Finset.range (i - t + 1),
            (-1 : ℝ) ^ s * ((j - t).choose s : ℝ) *
              (((n - k - t) - s).choose ((i - t) - s) : ℝ) := by
      have hsplit_range : (∑ u ∈ Finset.range (i + 1),
          (-1 : ℝ) ^ u * (j.choose u : ℝ) * (u.choose t : ℝ) *
            ((n - k - u).choose (i - u) : ℝ)) =
          ∑ s ∈ Finset.range (i - t + 1),
            (-1 : ℝ) ^ (t + s) * (j.choose (t + s) : ℝ) * ((t + s).choose t : ℝ) *
              ((n - k - (t + s)).choose (i - (t + s)) : ℝ) := by
        have hi_eq : i + 1 = t + (i - t + 1) := by omega
        rw [hi_eq, Finset.sum_range_add]
        have hzero : (∑ u ∈ Finset.range t,
            (-1 : ℝ) ^ u * (j.choose u : ℝ) * (u.choose t : ℝ) *
              ((n - k - u).choose (i - u) : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hu)]
          simp
        rw [hzero, zero_add]
      rw [hsplit_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcmul : (j.choose (t + s) : ℝ) * ((t + s).choose t : ℝ) =
          (j.choose t : ℝ) * ((j - t).choose s : ℝ) := by
        have hnat := Nat.choose_mul (n := j) (k := t + s) (s := t) (Nat.le_add_right t s)
        rw [Nat.add_sub_cancel_left] at hnat
        exact_mod_cast hnat
      rw [pow_add, show (-1 : ℝ) ^ t * (-1 : ℝ) ^ s * (j.choose (t + s) : ℝ) *
          ((t + s).choose t : ℝ) =
          (-1 : ℝ) ^ t * (-1 : ℝ) ^ s * ((j.choose (t + s) : ℝ) * ((t + s).choose t : ℝ)) by ring,
        hcmul, show n - k - (t + s) = (n - k - t) - s by omega,
        show i - (t + s) = (i - t) - s by omega]
      ring
    rw [hshift, chu_alternating_sum (j - t) (i - t) (n - k - t) (by omega) (by omega),
      show n - k - t - (j - t) = n - k - j by omega]
    ring
  · have hj_zero : (j.choose t : ℝ) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have hsum_zero : (∑ u ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ u * (j.choose u : ℝ) * (u.choose t : ℝ) *
          ((n - k - u).choose (i - u) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hut : u < t
      · rw [Nat.choose_eq_zero_of_lt hut]
        simp
      · rw [Nat.choose_eq_zero_of_lt (show j < u by omega)]
        simp
    rw [hj_zero, hsum_zero]
    ring

/-- **Simultaneous Diagonalization of Johnson Basis Matrices (`main.tex:552, 589`)**: when `j ≤ k`
and `2 * k ≤ n`, each basis matrix `johnsonBasisMatrix n k i` acts on `johnsonEigenspace n k j` with
eigenvalue `eberleinPoly i.val (j : ℝ) n k`. -/
theorem johnsonBasisMatrix_mulVec_eigenspace {n k j : ℕ} (hjk : j ≤ k) (h2k : 2 * k ≤ n)
    (i : Fin (k + 1)) {v : {s : Finset (Fin n) // s.card = k} → ℝ}
    (hv : v ∈ johnsonEigenspace n k j) :
    (johnsonBasisMatrix n k i) *ᵥ v = eberleinPoly i.val (j : ℝ) n k • v := by
  rcases hv with ⟨g, hg, rfl⟩
  have hik : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
  ext A
  simp only [Pi.smul_apply, smul_eq_mul]
  have hlhs : ((johnsonBasisMatrix n k i) *ᵥ ((inclusionMatrix n j k)ᵀ.mulVecLin g)) A =
      ∑ S : {s : Finset (Fin n) // s.card = j},
        g S * ((Finset.univ.filter fun B : {s : Finset (Fin n) // s.card = k} ↦
          S.1 ⊆ B.1 ∧ (A.1 ∩ B.1).card = k - i.val).card : ℝ) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mulVecLin_apply, Matrix.transpose_apply,
      inclusionMatrix, Matrix.of_apply, johnsonBasisMatrix_apply]
    trans ∑ B : {s : Finset (Fin n) // s.card = k}, ∑ S : {s : Finset (Fin n) // s.card = j},
        g S * ((if S.1 ⊆ B.1 then (1 : ℝ) else 0) *
          (if (A.1 ∩ B.1).card = k - i.val then 1 else 0))
    · refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      by_cases h1 : S.1 ⊆ B.1 <;> by_cases h2 : (A.1 ∩ B.1).card = k - i.val <;> simp [h1, h2]
  rw [hlhs]
  have hpart : (∑ S : {s : Finset (Fin n) // s.card = j},
      g S * ((Finset.univ.filter fun B : {s : Finset (Fin n) // s.card = k} ↦
        S.1 ⊆ B.1 ∧ (A.1 ∩ B.1).card = k - i.val).card : ℝ)) =
      ∑ u ∈ Finset.range (j + 1),
        (∑ S ∈ Finset.univ.filter (fun S : {s : Finset (Fin n) // s.card = j} ↦
          (S.1 \ A.1).card = u), g S) *
          (if u ≤ i.val then
            ((k - j + u).choose i.val : ℝ) * ((n - k - u).choose (i.val - u) : ℝ)
          else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : {s : Finset (Fin n) // s.card = j} ↦
      (S.1 \ A.1).card) (t := Finset.range (j + 1)) (fun S _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_card Finset.sdiff_subset).trans_eq S.2)))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hu : (S.1 \ A.1).card = u := (Finset.mem_filter.mp hS).2
    rw [card_extensions_at_johnson_dist hik (by omega) A S hjk, hu]
    split_ifs <;> simp [Nat.cast_mul]
  rw [hpart]
  let summand (u : ℕ) : ℝ :=
    if u ≤ i.val then
      (-1 : ℝ) ^ u * (j.choose u : ℝ) * ((k - j + u).choose i.val : ℝ) *
        ((n - k - u).choose (i.val - u) : ℝ) *
        (((inclusionMatrix n j k)ᵀ.mulVecLin g) A)
    else 0
  have h1 : (∑ u ∈ Finset.range (j + 1),
      (∑ S ∈ Finset.univ.filter (fun S : {s : Finset (Fin n) // s.card = j} ↦
        (S.1 \ A.1).card = u), g S) *
        (if u ≤ i.val then
          ((k - j + u).choose i.val : ℝ) * ((n - k - u).choose (i.val - u) : ℝ)
        else 0)) =
      ∑ u ∈ Finset.range (j + 1), summand u := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huj : u ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [harmonicKer_layer_sum g hg A u huj]
    dsimp only [summand]
    by_cases hui : u ≤ i.val
    · simp only [hui, ↓reduceIte]
      ring
    · simp [hui]
  have h2 : ∑ u ∈ Finset.range (j + 1), summand u =
      ∑ u ∈ Finset.range (max j i.val + 1), summand u := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left j i.val))) ?_
    intro u _ hnot
    have huj : j < u := by
      simp only [Finset.mem_range] at hnot
      omega
    dsimp only [summand]
    rw [Nat.choose_eq_zero_of_lt huj]
    simp
  have h3 : ∑ u ∈ Finset.range (i.val + 1), summand u =
      ∑ u ∈ Finset.range (max j i.val + 1), summand u := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right j i.val))) ?_
    intro u _ hnot
    have hui : ¬ u ≤ i.val := by
      simp only [Finset.mem_range] at hnot
      omega
    simp [summand, hui]
  have h4 : ∑ u ∈ Finset.range (i.val + 1), summand u =
      (∑ u ∈ Finset.range (i.val + 1),
        (-1 : ℝ) ^ u * (j.choose u : ℝ) * ((k - j + u).choose i.val : ℝ) *
          ((n - k - u).choose (i.val - u) : ℝ)) *
        (((inclusionMatrix n j k)ᵀ.mulVecLin g) A) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hui : u ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    simp [summand, hui]
  rw [h1, h2, ← h3, h4, vandermonde_eberlein_identity hik hjk h2k]

end HarmonicEigenspaces

end Papers.arxiv_2601_01962

end
