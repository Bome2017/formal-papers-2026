module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part II", arXiv:2606.29404 (v1),
   https://arxiv.org/abs/2606.29404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29404.PolymerGas
public import Papers.arxiv_2606_29404.PartitionMayerBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Polymer Partition Function Factorization

This module formalizes the finite- and infinite-volume polymer factorization
$Z_\Lambda(z) = (1 + z)^\Lambda \Xi_\Lambda(w)$ (Subsection 2.7, display at line 378) from
`arXiv:2606.29404v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.29404».volPartitionFun_finset_eq_prod_mul_polymerPartitionFun`: finite-volume
  factorization $Z_F(z) = \big(\prod_{x \in F} (1 + z(x))\big) \Xi_F(w)$ for
  $w(P) = (z / (1 + z))^P \varphi(P) \mathbf 1_{\{|P| \ge 2\}}$.
* `Papers.«arxiv-2606.29404».volPartitionFun_eq_tprod_mul_polymerPartitionFun`: infinite-volume
  polymer factorization $Z_\Lambda(z) = \big(\prod_{x \in \Lambda} (1 + z(x))\big) \Xi_\Lambda(w)$
  on simultaneously $|z|$-finite and $r$-finite reference volumes $\Lambda \subseteq \mathbb X$.

## Source correspondence

* `arXiv:2606.29404v1`, Subsection 2.7 (display at line 378).
-/

public section

namespace Papers.arxiv_2606_29404

open scoped ENNReal NNReal

private lemma finsetConfig_injective_pf {X : Type*} :
    Function.Injective (finsetConfig : Finset X → X →₀ ℕ) := fun S₁ S₂ h ↦
  Finset.ext fun y ↦ by
    have hy := congrArg (fun f : X →₀ ℕ ↦ f y) h
    rw [finsetConfig_apply, finsetConfig_apply] at hy
    by_cases h1 : y ∈ S₁ <;> by_cases h2 : y ∈ S₂ <;> simp_all

private lemma finsetConfig_union_of_disjoint_pf {X : Type*} [DecidableEq X] {A B : Finset X}
    (h : Disjoint A B) : finsetConfig (A ∪ B) = finsetConfig A + finsetConfig B := by
  rw [finsetConfig_def, finsetConfig_def, finsetConfig_def, Finset.sum_union h]

private lemma finsetConfig_insert_of_notMem_pf {X : Type*} [DecidableEq X] {x : X} {S : Finset X}
    (hx : x ∉ S) : finsetConfig (insert x S) = diracConfig x + finsetConfig S := by
  rw [finsetConfig_def, Finset.sum_insert hx, ← finsetConfig_def]

private lemma finsetPow_insert_of_notMem_pf {X M : Type*} [DecidableEq X] [CommMonoid M]
    (w : X → M) {x : X} {S : Finset X} (hx : x ∉ S) :
    finsetPow w (insert x S) = w x * finsetPow w S := by
  rw [finsetPow_def, Finset.prod_insert hx, ← finsetPow_def]

private lemma multiChoose_finsetConfig_of_subset_pf {X : Type*} {S Y : Finset X} (hYS : Y ⊆ S) :
    multiChoose (finsetConfig S) (finsetConfig Y) = 1 := by
  have hle : finsetConfig Y ≤ finsetConfig S := fun x ↦ by
    rw [finsetConfig_apply, finsetConfig_apply]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hYS h1) h2
    · exact zero_le_one
    · exact le_rfl
  rw [multiChoose_def]; simp only [hle, ↓reduceIte]; unfold Finsupp.prod
  refine Finset.prod_eq_one fun x hx ↦ ?_
  rw [Finsupp.mem_support_iff, finsetConfig_apply] at hx
  dsimp only
  split_ifs at hx with hxS
  · rw [finsetConfig_apply, finsetConfig_apply]; simp only [hxS, ↓reduceIte]
    split_ifs <;> decide
  · exact absurd rfl hx

private lemma sum_poissonAntidiag_finsetConfig_pf {X M : Type*} [DecidableEq X] [AddCommMonoid M]
    (S : Finset X) (g : (X →₀ ℕ) → (X →₀ ℕ) → M) :
    ∑ kk' ∈ poissonAntidiag (finsetConfig S), g kk'.1 kk'.2 =
      ∑ Y ∈ S.powerset, g (finsetConfig Y) (finsetConfig (S \ Y)) := by
  symm
  refine Finset.sum_bij (fun Y _ ↦ (finsetConfig Y, finsetConfig (S \ Y)))
    (fun Y hY ↦ mem_poissonAntidiag.mpr (by
      rw [← finsetConfig_union_of_disjoint_pf disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hY)]))
    (fun Y₁ _ Y₂ _ heq ↦ finsetConfig_injective_pf (congrArg Prod.fst heq))
    (fun ⟨k₁, k₂⟩ hkk' ↦ by
      have hadd := mem_poissonAntidiag.mp hkk'
      have hsub : k₁.support ⊆ S := fun y hy ↦ by
        have hk1 : 1 ≤ k₁ y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
        have hsum : k₁ y + k₂ y = finsetConfig S y := by
          simpa [Finsupp.add_apply] using congrArg (fun f : X →₀ ℕ ↦ f y) hadd
        rw [finsetConfig_apply] at hsum; by_contra hyS; simp [hyS] at hsum; lia
      have hk1_eq : finsetConfig k₁.support = k₁ := by
        ext y
        have hsum : k₁ y + k₂ y = finsetConfig S y := by
          simpa [Finsupp.add_apply] using congrArg (fun f : X →₀ ℕ ↦ f y) hadd
        rw [finsetConfig_apply] at hsum ⊢
        by_cases hy : y ∈ k₁.support
        · have hyS : y ∈ S := hsub hy; simp only [hyS, ↓reduceIte] at hsum
          have hk1 : k₁ y ≠ 0 := Finsupp.mem_support_iff.mp hy; simp only [hy, ↓reduceIte]; lia
        · simp [hy, Finsupp.notMem_support_iff.mp hy]
      have hk2_eq : finsetConfig (S \ k₁.support) = k₂ := by
        have h1 : finsetConfig k₁.support + finsetConfig (S \ k₁.support) =
            finsetConfig k₁.support + k₂ := by
          rw [← finsetConfig_union_of_disjoint_pf disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hsub, hk1_eq, hadd]
        exact add_left_cancel h1
      exact ⟨k₁.support, Finset.mem_powerset.mpr hsub, Prod.ext hk1_eq hk2_eq⟩)
    fun _ _ ↦ rfl

private lemma boltzmannFactor_insert_finsetConfig {X : Type*} [DecidableEq X]
    (V : Potential X) {x : X} {S : Finset X} (hxS : x ∉ S) :
    boltzmannFactor V (diracConfig x + finsetConfig S) =
      ∑ Y ∈ S.powerset,
        ursellFun V (finsetConfig (insert x Y)) * boltzmannFactor V (finsetConfig (S \ Y)) := by
  rw [← shiftDeriv_apply (diracConfig x) (boltzmannFactor V),
    boltzmannFactor_eq_convExp_ursellFun, shiftDeriv_dirac_convExp x (ursellFun_zero V),
    ← boltzmannFactor_eq_convExp_ursellFun, poissonConv_comm, poissonConv_apply]
  trans ∑ kk' ∈ poissonAntidiag (finsetConfig S),
      ((multiChoose (finsetConfig S) kk'.1 : ℂ) *
        shiftDeriv (diracConfig x) (ursellFun V) kk'.1 * boltzmannFactor V kk'.2)
  · rfl
  rw [sum_poissonAntidiag_finsetConfig_pf S fun k₁ k₂ ↦
    (multiChoose (finsetConfig S) k₁ : ℂ) * shiftDeriv (diracConfig x) (ursellFun V) k₁ *
      boltzmannFactor V k₂]
  refine Finset.sum_congr rfl fun Y hY ↦ ?_
  have hYS : Y ⊆ S := Finset.mem_powerset.mp hY
  have hxY : x ∉ Y := fun hx ↦ hxS (hYS hx)
  rw [multiChoose_finsetConfig_of_subset_pf hYS, Nat.cast_one, one_mul, shiftDeriv_apply,
    finsetConfig_insert_of_notMem_pf hxY]

private lemma sum_powerset_double_reassoc {X M : Type*} [DecidableEq X] [CommSemiring M]
    (F : Finset X) (a : X → M) (b c : Finset X → M) :
    ∑ Y ∈ F.powerset, finsetPow a Y * b Y * ∑ Z ∈ (F \ Y).powerset, finsetPow a Z * c Z =
      ∑ S ∈ F.powerset, finsetPow a S * ∑ Y ∈ S.powerset, b Y * c (S \ Y) := by
  simp_rw [Finset.mul_sum, Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 ∪ p.2, p.1⟩)
    (fun ⟨Y, Z⟩ hp ↦ by
      rcases Finset.mem_sigma.mp hp with ⟨hYF, hZFY⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset
        (Finset.mem_powerset.mp hYF)
        ((Finset.mem_powerset.mp hZFY).trans Finset.sdiff_subset)),
        Finset.mem_powerset.mpr Finset.subset_union_left⟩)
    (fun ⟨Y₁, Z₁⟩ hp₁ ⟨Y₂, Z₂⟩ hp₂ heq ↦ by
      have hD1 : Disjoint Y₁ Z₁ := disjoint_sdiff_self_right.mono_right
        (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₁).2)
      have hD2 : Disjoint Y₂ Z₂ := disjoint_sdiff_self_right.mono_right
        (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₂).2)
      rcases Sigma.mk.inj_iff.mp heq with ⟨hu, hrest⟩
      have hY : Y₁ = Y₂ := eq_of_heq hrest
      subst hY
      have hZ := congrArg (· \ Y₁) hu
      rw [Finset.union_sdiff_cancel_left hD1, Finset.union_sdiff_cancel_left hD2] at hZ
      exact Sigma.ext rfl (heq_of_eq hZ))
    (fun ⟨S, Y⟩ hp ↦ by
      rcases Finset.mem_sigma.mp hp with ⟨hSF, hYS⟩
      have hY' := Finset.mem_powerset.mp hYS
      exact ⟨⟨Y, S \ Y⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr
        (hY'.trans (Finset.mem_powerset.mp hSF)), Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSF) Finset.Subset.rfl)⟩,
        Sigma.ext (Finset.union_sdiff_of_subset hY') HEq.rfl⟩)
    fun ⟨Y, Z⟩ hp ↦ by
      have hD : Disjoint Y Z := disjoint_sdiff_self_right.mono_right
        (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2)
      dsimp only
      rw [Finset.union_sdiff_cancel_left hD, finsetPow_def, finsetPow_def, finsetPow_def,
        Finset.prod_union hD]
      ring

private lemma sum_filter_x_eq_sum_powerset {X M : Type*} [DecidableEq X] [AddCommMonoid M]
    {x : X} {F : Finset X} (hxF : x ∉ F) (g : Polymer X → M) :
    ∑ P ∈ (polymersInFinset (insert x F)).filter (fun P ↦ x ∈ P.1), g P =
      ∑ Y ∈ F.powerset, g ⟨insert x Y, Finset.insert_nonempty x Y⟩ := by
  symm
  refine Finset.sum_bij (fun Y _ ↦ ⟨insert x Y, Finset.insert_nonempty x Y⟩)
    (fun Y hY ↦ Finset.mem_filter.mpr ⟨mem_polymersInFinset.mpr
      (Finset.insert_subset_insert x (Finset.mem_powerset.mp hY)), Finset.mem_insert_self x Y⟩)
    (fun Y₁ hY₁ Y₂ hY₂ heq ↦ by
      have hx₁ : x ∉ Y₁ := fun hx ↦ hxF (Finset.mem_powerset.mp hY₁ hx)
      have hx₂ : x ∉ Y₂ := fun hx ↦ hxF (Finset.mem_powerset.mp hY₂ hx)
      have her := congrArg (fun P : Polymer X ↦ P.1.erase x) heq
      dsimp only at her
      rwa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] at her)
    (fun P hP ↦ by
      rcases Finset.mem_filter.mp hP with ⟨hPG, hxP⟩
      exact ⟨P.1.erase x, Finset.mem_powerset.mpr
        (Finset.erase_subset_erase x (mem_polymersInFinset.mp hPG) |>.trans
          (Finset.erase_insert hxF).subset),
        Subtype.ext (Finset.insert_erase hxP)⟩)
    fun _ _ ↦ rfl

private lemma finset_powerset_insert_sum {X M : Type*} [DecidableEq X] [CommSemiring M]
    {x : X} {F : Finset X} (hxF : x ∉ F) (z : X → M) (κ : Finset X → M) :
    ∑ S ∈ (insert x F).powerset, finsetPow z S * κ S =
      (∑ S ∈ F.powerset, finsetPow z S * κ S) +
        z x * ∑ S ∈ F.powerset, finsetPow z S * κ (insert x S) := by
  rw [Finset.powerset_insert, Finset.sum_union
    (Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ by
      rcases Finset.mem_image.mp hS₂ with ⟨T, _, rfl⟩
      exact hxF (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self x T))),
    Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq ↦ by
      have hx₁ : x ∉ T₁ := fun hx ↦ hxF (Finset.mem_powerset.mp hT₁ hx)
      have hx₂ : x ∉ T₂ := fun hx ↦ hxF (Finset.mem_powerset.mp hT₂ hx)
      have her := congrArg (·.erase x) heq
      rwa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] at her),
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hxS : x ∉ S := fun hx ↦ hxF (Finset.mem_powerset.mp hS hx)
  rw [finsetPow_insert_of_notMem_pf z hxS, mul_assoc]

private lemma sum_finsetPow_boltzmann_eq_prod_mul_polymerPartitionFun {X : Type*}
    {V : Potential X} (hV0 : ∀ x : X, V (diracConfig x) = 0) {z : X → ℂ}
    (hz1 : ∀ x : X, z x ≠ -1) (G : Finset X) :
    ∑ S ∈ G.powerset, finsetPow z S * boltzmannFactor V (finsetConfig S) =
      (∏ x ∈ G, (1 + z x)) *
        polymerPartitionFun (inducedPolymerWeight V z) (G : Set X) := by
  classical
  induction G using Finset.strongInduction with
  | H G ih =>
    by_cases hG : G = ∅
    · subst hG; simp
    · rcases Finset.nonempty_iff_ne_empty.mpr hG with ⟨x, hxG⟩
      let F := G.erase x
      have hxF : x ∉ F := Finset.notMem_erase x G
      have hGF : G = insert x F := (Finset.insert_erase hxG).symm
      have hF_sub : F ⊂ G := Finset.erase_ssubset hxG
      let w := inducedPolymerWeight V z
      have hnz : ∀ y : X, 1 + z y ≠ 0 :=
        fun y h ↦ hz1 y (eq_neg_iff_add_eq_zero.mpr (add_comm 1 (z y) ▸ h))
      have hins := polymerPartitionFun_insert w G x
      rw [show G.erase x = F from rfl] at hins
      have hsum_F_split :
          (∏ y ∈ G, (1 + z y)) *
              ∑ P ∈ (polymersInFinset G).filter (fun P ↦ x ∈ P.1),
                w P * polymerPartitionFun w ((G \ P.1 : Finset X) : Set X) =
            z x * ∑ Y ∈ F.powerset.erase ∅,
              finsetPow z Y * ursellFun V (finsetConfig (insert x Y)) *
                ((∏ y ∈ F \ Y, (1 + z y)) *
                  polymerPartitionFun w ((F \ Y : Finset X) : Set X)) := by
        rw [Finset.mul_sum]
        conv_lhs =>
          rw [hGF, sum_filter_x_eq_sum_powerset hxF fun P ↦
            (∏ y ∈ insert x F, (1 + z y)) *
              (w P * polymerPartitionFun w ((insert x F \ P.1 : Finset X) : Set X))]
        rw [← Finset.add_sum_erase F.powerset _ (Finset.mem_powerset.mpr (Finset.empty_subset F))]
        have hzero0 : (∏ y ∈ insert x F, (1 + z y)) *
            (w ⟨insert x ∅, Finset.insert_nonempty x ∅⟩ *
              polymerPartitionFun w ((insert x F \ insert x ∅ : Finset X) : Set X)) = 0 := by
          simp [w, inducedPolymerWeight_apply]
        rw [hzero0, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y hY ↦ ?_
        have hY_ne : Y ≠ ∅ := (Finset.mem_erase.mp hY).1
        have hYF : Y ⊆ F := Finset.mem_powerset.mp (Finset.mem_erase.mp hY).2
        have hxY : x ∉ Y := fun hx ↦ hxF (hYF hx)
        have hcard : 2 ≤ (insert x Y).card := by
          rw [Finset.card_insert_of_notMem hxY]
          exact Nat.succ_le_succ (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hY_ne))
        have hsdiff : insert x F \ insert x Y = F \ Y := Finset.ext fun u ↦ by
          by_cases hux : u = x <;> simp [hux, hxF]
        have hprodG : ∏ y ∈ insert x F, (1 + z y) =
            (1 + z x) * (∏ y ∈ Y, (1 + z y)) * (∏ y ∈ F \ Y, (1 + z y)) := by
          rw [Finset.prod_insert hxF, ← Finset.prod_sdiff hYF,
            mul_comm (∏ y ∈ F \ Y, (1 + z y)), mul_assoc]
        have hw_eq : (1 + z x) * (∏ y ∈ Y, (1 + z y)) *
              w ⟨insert x Y, Finset.insert_nonempty x Y⟩ =
            z x * finsetPow z Y * ursellFun V (finsetConfig (insert x Y)) := by
          have hw_val : w ⟨insert x Y, Finset.insert_nonempty x Y⟩ =
              finsetPow (fun y ↦ z y / (1 + z y)) (insert x Y) *
                ursellFun V (finsetConfig (insert x Y)) := by
            dsimp only [w]; rw [inducedPolymerWeight_apply]
            split_ifs with hcard'
            · rfl
            · exact absurd hcard hcard'
          rw [hw_val, finsetPow_insert_of_notMem_pf _ hxY, finsetPow_def, finsetPow_def]
          have hzx_cancel : (1 + z x) * (z x / (1 + z x)) = z x :=
            mul_div_cancel₀ (z x) (hnz x)
          have hY_cancel : (∏ y ∈ Y, (1 + z y)) * (∏ y ∈ Y, z y / (1 + z y)) = ∏ y ∈ Y, z y := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun y _ ↦ mul_div_cancel₀ (z y) (hnz y)
          calc (1 + z x) * (∏ y ∈ Y, (1 + z y)) *
                (z x / (1 + z x) * (∏ y ∈ Y, z y / (1 + z y)) *
                  ursellFun V (finsetConfig (insert x Y)))
              = ((1 + z x) * (z x / (1 + z x))) *
                  ((∏ y ∈ Y, (1 + z y)) * (∏ y ∈ Y, z y / (1 + z y))) *
                  ursellFun V (finsetConfig (insert x Y)) := by ring
            _ = z x * (∏ y ∈ Y, z y) * ursellFun V (finsetConfig (insert x Y)) := by
                rw [hzx_cancel, hY_cancel]
        rw [hsdiff, hprodG]
        calc ((1 + z x) * (∏ y ∈ Y, (1 + z y)) * (∏ y ∈ F \ Y, (1 + z y))) *
              (w ⟨insert x Y, Finset.insert_nonempty x Y⟩ *
                polymerPartitionFun w ((F \ Y : Finset X) : Set X))
            = ((1 + z x) * (∏ y ∈ Y, (1 + z y)) * w ⟨insert x Y, Finset.insert_nonempty x Y⟩) *
                ((∏ y ∈ F \ Y, (1 + z y)) *
                  polymerPartitionFun w ((F \ Y : Finset X) : Set X)) := by ring
          _ = z x * (finsetPow z Y * ursellFun V (finsetConfig (insert x Y)) *
                ((∏ y ∈ F \ Y, (1 + z y)) *
                  polymerPartitionFun w ((F \ Y : Finset X) : Set X))) := by
              rw [hw_eq]; ring
      have hih_F : ∑ S ∈ F.powerset, finsetPow z S * boltzmannFactor V (finsetConfig S) =
          (∏ x ∈ F, (1 + z x)) * polymerPartitionFun w (F : Set X) := ih F hF_sub
      have hih_diff : ∀ Y ∈ F.powerset.erase ∅,
          (∏ y ∈ F \ Y, (1 + z y)) * polymerPartitionFun w ((F \ Y : Finset X) : Set X) =
            ∑ Z ∈ (F \ Y).powerset, finsetPow z Z * boltzmannFactor V (finsetConfig Z) := by
        intro Y _
        exact (ih (F \ Y) (Finset.sdiff_subset.trans_ssubset hF_sub)).symm
      have hprod_F_eq : (∏ y ∈ G, (1 + z y)) * polymerPartitionFun w (F : Set X) =
          (∑ S ∈ F.powerset, finsetPow z S * boltzmannFactor V (finsetConfig S)) +
            z x * (finsetPow z ∅ * ursellFun V (finsetConfig (insert x ∅)) *
              ∑ Z ∈ (F \ ∅).powerset, finsetPow z Z * boltzmannFactor V (finsetConfig Z)) := by
        have hG_prod : ∏ y ∈ G, (1 + z y) = (1 + z x) * ∏ y ∈ F, (1 + z y) := by
          rw [hGF, Finset.prod_insert hxF]
        have hu0 : ursellFun V (finsetConfig (insert x ∅)) = 1 := by
          rw [show insert x (∅ : Finset X) = {x} from rfl, finsetConfig_singleton,
            ursellFun_diracConfig, hV0 x, expNeg_zero]
        rw [hG_prod, mul_assoc, ← hih_F, one_add_mul, finsetPow_empty, hu0, Finset.sdiff_empty,
          one_mul, one_mul]
      rw [hins, mul_add, hprod_F_eq, hsum_F_split]
      have hcomb :
          (finsetPow z ∅ * ursellFun V (finsetConfig (insert x ∅)) *
              ∑ Z ∈ (F \ ∅).powerset, finsetPow z Z * boltzmannFactor V (finsetConfig Z)) +
            ∑ Y ∈ F.powerset.erase ∅,
              finsetPow z Y * ursellFun V (finsetConfig (insert x Y)) *
                ((∏ y ∈ F \ Y, (1 + z y)) *
                  polymerPartitionFun w ((F \ Y : Finset X) : Set X)) =
            ∑ Y ∈ F.powerset, finsetPow z Y * ursellFun V (finsetConfig (insert x Y)) *
              ∑ Z ∈ (F \ Y).powerset, finsetPow z Z * boltzmannFactor V (finsetConfig Z) := by
        rw [← Finset.add_sum_erase F.powerset _ (Finset.mem_powerset.mpr (Finset.empty_subset F))]
        congr 1
        refine Finset.sum_congr rfl fun Y hY ↦ ?_
        rw [hih_diff Y hY]
      rw [add_assoc, ← mul_add, hcomb, sum_powerset_double_reassoc]
      have hboltz : ∀ S ∈ F.powerset,
          ∑ Y ∈ S.powerset,
              ursellFun V (finsetConfig (insert x Y)) * boltzmannFactor V (finsetConfig (S \ Y)) =
            boltzmannFactor V (finsetConfig (insert x S)) := fun S hS ↦ by
        have hxS : x ∉ S := fun hx ↦ hxF (Finset.mem_powerset.mp hS hx)
        rw [finsetConfig_insert_of_notMem_pf hxS]
        exact (boltzmannFactor_insert_finsetConfig V hxS).symm
      calc ∑ S ∈ G.powerset, finsetPow z S * boltzmannFactor V (finsetConfig S)
          = (∑ S ∈ F.powerset, finsetPow z S * boltzmannFactor V (finsetConfig S)) +
              z x * ∑ S ∈ F.powerset,
                finsetPow z S * boltzmannFactor V (finsetConfig (insert x S)) := by
            rw [hGF, finset_powerset_insert_sum hxF]
        _ = (∑ S ∈ F.powerset, finsetPow z S * boltzmannFactor V (finsetConfig S)) +
              z x * ∑ S ∈ F.powerset, finsetPow z S *
                ∑ Y ∈ S.powerset, ursellFun V (finsetConfig (insert x Y)) *
                  boltzmannFactor V (finsetConfig (S \ Y)) := by
            congr 2; exact Finset.sum_congr rfl fun S hS ↦ by rw [hboltz S hS]

/-- Finite-volume polymer factorization (Subsection 2.7, display at line 378): for a simple
potential $V$ with $V(\delta_x) = 0$ and activity $z : \mathbb X \to \mathbb C \setminus \{-1\}$
on $F \Subset \mathbb X$,
$Z_F(z) = \big(\prod_{x \in F} (1 + z(x))\big) \Xi_F(w)$. -/
theorem volPartitionFun_finset_eq_prod_mul_polymerPartitionFun {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (hV0 : ∀ x : X, V (diracConfig x) = 0)
    {z : X → ℂ} (hz1 : ∀ x : X, z x ≠ -1) (F : Finset X) :
    volPartitionFun V z (F : Set X) =
      (∏ x ∈ F, (1 + z x)) *
        polymerPartitionFun (inducedPolymerWeight V z) (F : Set X) := by
  classical
  let e : {S : Finset X // (S : Set X) ⊆ (F : Set X)} ≃ F.powerset :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powerset.mpr (Finset.coe_subset.mp S.2)⟩
      invFun := fun S ↦ ⟨S.1, Finset.coe_subset.mpr (Finset.mem_powerset.mp S.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hts : (∑' S : {S : Finset X // (S : Set X) ⊆ (F : Set X)},
        finsetPow z S.1 * boltzmannFactor V (finsetConfig S.1)) =
      ∑' S : F.powerset, finsetPow z S.1 * boltzmannFactor V (finsetConfig S.1) :=
    e.tsum_eq fun S : F.powerset ↦ finsetPow z S.1 * boltzmannFactor V (finsetConfig S.1)
  rw [hV.volPartitionFun_eq_tsum_finsetPow z (F : Set X), hts, tsum_fintype,
    Finset.sum_coe_sort F.powerset (fun S ↦ finsetPow z S * boltzmannFactor V (finsetConfig S))]
  exact sum_finsetPow_boltzmann_eq_prod_mul_polymerPartitionFun hV0 hz1 F

private lemma polymerPartitionFunReal_insert {X : Type*} [DecidableEq X] (u : Polymer X → ℝ)
    (G : Finset X) (x : X) :
    polymerPartitionFunReal u (G : Set X) =
      polymerPartitionFunReal u ((G.erase x : Finset X) : Set X) +
        ∑ P ∈ (polymersInFinset G).filter (fun P ↦ x ∈ P.1),
          u P * polymerPartitionFunReal u ((G \ P.1 : Finset X) : Set X) := by
  have hc := congrArg Complex.re (polymerPartitionFun_insert (fun P ↦ (u P : ℂ)) G x)
  simpa only [polymerPartitionFunReal_def, Complex.add_re, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hc

private lemma polymerPartitionFunReal_nonneg_norm {X : Type*} (w : Polymer X → ℂ) (F : Finset X) :
    0 ≤ polymerPartitionFunReal (fun P ↦ ‖w P‖) (F : Set X) := by
  rw [polymerPartitionFunReal_def, polymerPartitionFun_eq_sum_finset]
  have hcast : ∑ p ∈ (polymersInFinset F).powerset,
        @ite _ ((p : Set (Polymer X)).PairwiseDisjoint Subtype.val)
          (Classical.propDecidable _) (∏ P ∈ p, (‖w P‖ : ℂ)) 0 =
      ((∑ p ∈ (polymersInFinset F).powerset,
        @ite _ ((p : Set (Polymer X)).PairwiseDisjoint Subtype.val)
          (Classical.propDecidable _) (∏ P ∈ p, ‖w P‖) 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hcast, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact Finset.prod_nonneg fun _ _ ↦ norm_nonneg _; exact le_rfl]

private lemma volPartitionFun_finset_norm_sum_le {X : Type*} {V : Potential X}
    (hV0 : ∀ x : X, V (diracConfig x) = 0) {z : X → ℂ} (hz1 : ∀ x : X, z x ≠ -1)
    (G : Finset X) :
    ∑ S ∈ G.powerset, ‖finsetPow z S * boltzmannFactor V (finsetConfig S)‖ ≤
      (∏ x ∈ G, (1 + ‖z x‖)) *
        polymerPartitionFunReal (fun P ↦ ‖inducedPolymerWeight V z P‖) (G : Set X) := by
  classical
  let w := inducedPolymerWeight V z
  let u : Polymer X → ℝ := fun P ↦ ‖w P‖
  have hnorm_term : ∀ S : Finset X,
      ‖finsetPow z S * boltzmannFactor V (finsetConfig S)‖ =
        finsetPow (fun y ↦ ‖z y‖) S * ‖boltzmannFactor V (finsetConfig S)‖ := fun S ↦ by
    rw [norm_mul, finsetPow_def, finsetPow_def, norm_prod]
  simp_rw [hnorm_term]
  induction G using Finset.strongInduction with
  | H G ih =>
    by_cases hG : G = ∅
    · subst hG; simp [polymerPartitionFunReal_def]
    · rcases Finset.nonempty_iff_ne_empty.mpr hG with ⟨x, hxG⟩
      let F := G.erase x
      have hxF : x ∉ F := Finset.notMem_erase x G
      have hGF : G = insert x F := (Finset.insert_erase hxG).symm
      have hF_sub : F ⊂ G := Finset.erase_ssubset hxG
      have hnz : ∀ y : X, 1 + z y ≠ 0 :=
        fun y h ↦ hz1 y (eq_neg_iff_add_eq_zero.mpr (add_comm 1 (z y) ▸ h))
      have hzx_le : ‖z x‖ ≤ (1 + ‖z x‖) * ‖z x / (1 + z x)‖ := by
        calc ‖z x‖ = ‖z x / (1 + z x) * (1 + z x)‖ := by rw [div_mul_cancel₀ _ (hnz x)]
          _ = ‖1 + z x‖ * ‖z x / (1 + z x)‖ := by rw [norm_mul, mul_comm]
          _ ≤ (1 + ‖z x‖) * ‖z x / (1 + z x)‖ :=
            mul_le_mul_of_nonneg_right (by simpa using norm_add_le (1 : ℂ) (z x)) (norm_nonneg _)
      have hzy_le : ∀ y : X, ‖z y‖ ≤ (1 + ‖z y‖) * ‖z y / (1 + z y)‖ := fun y ↦ by
        calc ‖z y‖ = ‖z y / (1 + z y) * (1 + z y)‖ := by rw [div_mul_cancel₀ _ (hnz y)]
          _ = ‖1 + z y‖ * ‖z y / (1 + z y)‖ := by rw [norm_mul, mul_comm]
          _ ≤ (1 + ‖z y‖) * ‖z y / (1 + z y)‖ :=
            mul_le_mul_of_nonneg_right (by simpa using norm_add_le (1 : ℂ) (z y)) (norm_nonneg _)
      have hins := polymerPartitionFunReal_insert u G x
      rw [show G.erase x = F from rfl] at hins
      have hboltz_le : ∀ S ∈ F.powerset,
          ‖boltzmannFactor V (finsetConfig (insert x S))‖ ≤
            ∑ Y ∈ S.powerset,
              ‖ursellFun V (finsetConfig (insert x Y))‖ *
                ‖boltzmannFactor V (finsetConfig (S \ Y))‖ := fun S hS ↦ by
        have hxS : x ∉ S := fun hx ↦ hxF (Finset.mem_powerset.mp hS hx)
        rw [finsetConfig_insert_of_notMem_pf hxS, boltzmannFactor_insert_finsetConfig V hxS]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun Y _ ↦ (norm_mul _ _).le)
      have hStep1 :
          ∑ S ∈ G.powerset,
              finsetPow (fun y ↦ ‖z y‖) S * ‖boltzmannFactor V (finsetConfig S)‖ ≤
            (∑ S ∈ F.powerset,
                finsetPow (fun y ↦ ‖z y‖) S * ‖boltzmannFactor V (finsetConfig S)‖) +
              ‖z x‖ * ∑ Y ∈ F.powerset,
                finsetPow (fun y ↦ ‖z y‖) Y * ‖ursellFun V (finsetConfig (insert x Y))‖ *
                  ∑ Z ∈ (F \ Y).powerset,
                    finsetPow (fun y ↦ ‖z y‖) Z * ‖boltzmannFactor V (finsetConfig Z)‖ := by
        rw [hGF, finset_powerset_insert_sum hxF]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine (Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (hboltz_le S hS)
          (by rw [finsetPow_def]; exact Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans
          (le_of_eq ?_)
        exact (sum_powerset_double_reassoc F (fun y ↦ ‖z y‖)
          (fun Y ↦ ‖ursellFun V (finsetConfig (insert x Y))‖)
          (fun Z ↦ ‖boltzmannFactor V (finsetConfig Z)‖)).symm
      have hStep2 :
          (∑ S ∈ F.powerset,
              finsetPow (fun y ↦ ‖z y‖) S * ‖boltzmannFactor V (finsetConfig S)‖) +
            ‖z x‖ * ∑ Y ∈ F.powerset,
              finsetPow (fun y ↦ ‖z y‖) Y * ‖ursellFun V (finsetConfig (insert x Y))‖ *
                ∑ Z ∈ (F \ Y).powerset,
                  finsetPow (fun y ↦ ‖z y‖) Z * ‖boltzmannFactor V (finsetConfig Z)‖ ≤
            (∏ y ∈ F, (1 + ‖z y‖)) * polymerPartitionFunReal u (F : Set X) +
              ‖z x‖ * ∑ Y ∈ F.powerset,
                finsetPow (fun y ↦ ‖z y‖) Y * ‖ursellFun V (finsetConfig (insert x Y))‖ *
                  ((∏ y ∈ F \ Y, (1 + ‖z y‖)) *
                    polymerPartitionFunReal u ((F \ Y : Finset X) : Set X)) := by
        refine add_le_add (ih F hF_sub)
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Y _ ↦ ?_) (norm_nonneg _))
        refine mul_le_mul_of_nonneg_left
          (ih (F \ Y) (Finset.sdiff_subset.trans_ssubset hF_sub)) ?_
        refine mul_nonneg ?_ (norm_nonneg _)
        rw [finsetPow_def]; exact Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      have hRHS_split :
          (∏ y ∈ F, (1 + ‖z y‖)) * polymerPartitionFunReal u (F : Set X) +
            ‖z x‖ * ∑ Y ∈ F.powerset,
              finsetPow (fun y ↦ ‖z y‖) Y * ‖ursellFun V (finsetConfig (insert x Y))‖ *
                ((∏ y ∈ F \ Y, (1 + ‖z y‖)) *
                  polymerPartitionFunReal u ((F \ Y : Finset X) : Set X)) =
            (1 + ‖z x‖) * (∏ y ∈ F, (1 + ‖z y‖)) * polymerPartitionFunReal u (F : Set X) +
              ∑ Y ∈ F.powerset.erase ∅,
                ‖z x‖ * (finsetPow (fun y ↦ ‖z y‖) Y * ‖ursellFun V (finsetConfig (insert x Y))‖ *
                  ((∏ y ∈ F \ Y, (1 + ‖z y‖)) *
                    polymerPartitionFunReal u ((F \ Y : Finset X) : Set X))) := by
        have hu0 : ‖ursellFun V (finsetConfig (insert x ∅))‖ = 1 := by
          rw [show insert x (∅ : Finset X) = {x} from rfl, finsetConfig_singleton,
            ursellFun_diracConfig, hV0 x, expNeg_zero, norm_one]
        rw [← Finset.add_sum_erase F.powerset _ (Finset.mem_powerset.mpr (Finset.empty_subset F))]
        simp only [finsetPow_empty, hu0, Finset.sdiff_empty, one_mul]
        rw [mul_add, Finset.mul_sum]; ring
      have hzero0 : u ⟨insert x ∅, Finset.insert_nonempty x ∅⟩ *
          polymerPartitionFunReal u ((insert x F \ insert x ∅ : Finset X) : Set X) = 0 := by
        simp [u, w, inducedPolymerWeight_apply]
      have htarget_eq :
          (∏ y ∈ G, (1 + ‖z y‖)) * polymerPartitionFunReal u (G : Set X) =
            (1 + ‖z x‖) * (∏ y ∈ F, (1 + ‖z y‖)) * polymerPartitionFunReal u (F : Set X) +
              ∑ Y ∈ F.powerset.erase ∅,
                (1 + ‖z x‖) * (∏ y ∈ Y, (1 + ‖z y‖)) *
                  u ⟨insert x Y, Finset.insert_nonempty x Y⟩ *
                  ((∏ y ∈ F \ Y, (1 + ‖z y‖)) *
                    polymerPartitionFunReal u ((F \ Y : Finset X) : Set X)) := by
        have hG_prod : ∏ y ∈ G, (1 + ‖z y‖) = (1 + ‖z x‖) * ∏ y ∈ F, (1 + ‖z y‖) := by
          rw [hGF, Finset.prod_insert hxF]
        rw [hins, mul_add]
        congr 1
        · rw [hG_prod, mul_assoc]
        · rw [Finset.mul_sum]
          conv_lhs =>
            rw [hGF, sum_filter_x_eq_sum_powerset hxF fun P ↦
              (∏ y ∈ insert x F, (1 + ‖z y‖)) *
                (u P * polymerPartitionFunReal u ((insert x F \ P.1 : Finset X) : Set X))]
          rw [← Finset.add_sum_erase F.powerset _
            (Finset.mem_powerset.mpr (Finset.empty_subset F)), hzero0, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun Y hY ↦ ?_
          have hYF : Y ⊆ F := Finset.mem_powerset.mp (Finset.mem_erase.mp hY).2
          have hsdiff : insert x F \ insert x Y = F \ Y := Finset.ext fun v ↦ by
            by_cases hvx : v = x <;> simp [hvx, hxF]
          have hprodGF : ∏ y ∈ insert x F, (1 + ‖z y‖) =
              (1 + ‖z x‖) * (∏ y ∈ Y, (1 + ‖z y‖)) * (∏ y ∈ F \ Y, (1 + ‖z y‖)) := by
            rw [Finset.prod_insert hxF, ← Finset.prod_sdiff hYF,
              mul_comm (∏ y ∈ F \ Y, (1 + ‖z y‖)), mul_assoc]
          rw [hsdiff, hprodGF]; ring
      have hterm_le : ∀ Y ∈ F.powerset.erase ∅,
          ‖z x‖ * (finsetPow (fun y ↦ ‖z y‖) Y * ‖ursellFun V (finsetConfig (insert x Y))‖ *
            ((∏ y ∈ F \ Y, (1 + ‖z y‖)) *
              polymerPartitionFunReal u ((F \ Y : Finset X) : Set X))) ≤
            (1 + ‖z x‖) * (∏ y ∈ Y, (1 + ‖z y‖)) *
              u ⟨insert x Y, Finset.insert_nonempty x Y⟩ *
              ((∏ y ∈ F \ Y, (1 + ‖z y‖)) *
                polymerPartitionFunReal u ((F \ Y : Finset X) : Set X)) := by
        intro Y hY
        have hY_ne : Y ≠ ∅ := (Finset.mem_erase.mp hY).1
        have hYF : Y ⊆ F := Finset.mem_powerset.mp (Finset.mem_erase.mp hY).2
        have hxY : x ∉ Y := fun hx ↦ hxF (hYF hx)
        have hcard : 2 ≤ (insert x Y).card := by
          rw [Finset.card_insert_of_notMem hxY]
          exact Nat.succ_le_succ (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hY_ne))
        have hu_eq : u ⟨insert x Y, Finset.insert_nonempty x Y⟩ =
            ‖z x / (1 + z x)‖ * (∏ y ∈ Y, ‖z y / (1 + z y)‖) *
              ‖ursellFun V (finsetConfig (insert x Y))‖ := by
          have hu_val : u ⟨insert x Y, Finset.insert_nonempty x Y⟩ =
              ‖finsetPow (fun y ↦ z y / (1 + z y)) (insert x Y) *
                ursellFun V (finsetConfig (insert x Y))‖ := by
            dsimp only [u, w]; rw [inducedPolymerWeight_apply]
            split_ifs with hcard'
            · rfl
            · exact absurd hcard hcard'
          rw [hu_val, norm_mul, finsetPow_insert_of_notMem_pf _ hxY, norm_mul, finsetPow_def,
            norm_prod]
        have hpow_le : finsetPow (fun y ↦ ‖z y‖) Y ≤
            (∏ y ∈ Y, (1 + ‖z y‖)) * (∏ y ∈ Y, ‖z y / (1 + z y)‖) := by
          have hprod_le : ∀ s : Finset X,
              ∏ y ∈ s, ‖z y‖ ≤ ∏ y ∈ s, (1 + ‖z y‖) * ‖z y / (1 + z y)‖ := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert y s hy ihs =>
              rw [Finset.prod_insert hy, Finset.prod_insert hy]
              exact mul_le_mul (hzy_le y) ihs (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                (by positivity)
          rw [finsetPow_def, ← Finset.prod_mul_distrib]
          exact hprod_le Y
        have hfac_nn : 0 ≤ (∏ y ∈ F \ Y, (1 + ‖z y‖)) *
            polymerPartitionFunReal u ((F \ Y : Finset X) : Set X) :=
          mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
            (polymerPartitionFunReal_nonneg_norm w (F \ Y))
        have hl_le : ‖z x‖ * finsetPow (fun y ↦ ‖z y‖) Y ≤
            (1 + ‖z x‖) * (∏ y ∈ Y, (1 + ‖z y‖)) *
              (‖z x / (1 + z x)‖ * (∏ y ∈ Y, ‖z y / (1 + z y)‖)) := by
          calc ‖z x‖ * finsetPow (fun y ↦ ‖z y‖) Y
              ≤ ((1 + ‖z x‖) * ‖z x / (1 + z x)‖) *
                  ((∏ y ∈ Y, (1 + ‖z y‖)) * (∏ y ∈ Y, ‖z y / (1 + z y)‖)) := by
                refine mul_le_mul hzx_le hpow_le ?_ (by positivity)
                rw [finsetPow_def]; exact Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
            _ = (1 + ‖z x‖) * (∏ y ∈ Y, (1 + ‖z y‖)) *
                  (‖z x / (1 + z x)‖ * (∏ y ∈ Y, ‖z y / (1 + z y)‖)) := by ring
        calc ‖z x‖ * (finsetPow (fun y ↦ ‖z y‖) Y * ‖ursellFun V (finsetConfig (insert x Y))‖ *
                ((∏ y ∈ F \ Y, (1 + ‖z y‖)) *
                  polymerPartitionFunReal u ((F \ Y : Finset X) : Set X)))
            = (‖z x‖ * finsetPow (fun y ↦ ‖z y‖) Y) *
                (‖ursellFun V (finsetConfig (insert x Y))‖ *
                  ((∏ y ∈ F \ Y, (1 + ‖z y‖)) *
                    polymerPartitionFunReal u ((F \ Y : Finset X) : Set X))) := by ring
          _ ≤ ((1 + ‖z x‖) * (∏ y ∈ Y, (1 + ‖z y‖)) *
                  (‖z x / (1 + z x)‖ * (∏ y ∈ Y, ‖z y / (1 + z y)‖))) *
                (‖ursellFun V (finsetConfig (insert x Y))‖ *
                  ((∏ y ∈ F \ Y, (1 + ‖z y‖)) *
                    polymerPartitionFunReal u ((F \ Y : Finset X) : Set X))) :=
              mul_le_mul_of_nonneg_right hl_le (mul_nonneg (norm_nonneg _) hfac_nn)
          _ = (1 + ‖z x‖) * (∏ y ∈ Y, (1 + ‖z y‖)) *
                u ⟨insert x Y, Finset.insert_nonempty x Y⟩ *
                ((∏ y ∈ F \ Y, (1 + ‖z y‖)) *
                  polymerPartitionFunReal u ((F \ Y : Finset X) : Set X)) := by
              rw [hu_eq]; ring
      calc ∑ S ∈ G.powerset, finsetPow (fun y ↦ ‖z y‖) S * ‖boltzmannFactor V (finsetConfig S)‖
          ≤ _ := hStep1.trans hStep2
        _ = (1 + ‖z x‖) * (∏ y ∈ F, (1 + ‖z y‖)) * polymerPartitionFunReal u (F : Set X) +
              ∑ Y ∈ F.powerset.erase ∅,
                ‖z x‖ * (finsetPow (fun y ↦ ‖z y‖) Y * ‖ursellFun V (finsetConfig (insert x Y))‖ *
                  ((∏ y ∈ F \ Y, (1 + ‖z y‖)) *
                    polymerPartitionFunReal u ((F \ Y : Finset X) : Set X))) := hRHS_split
        _ ≤ (1 + ‖z x‖) * (∏ y ∈ F, (1 + ‖z y‖)) * polymerPartitionFunReal u (F : Set X) +
              ∑ Y ∈ F.powerset.erase ∅,
                (1 + ‖z x‖) * (∏ y ∈ Y, (1 + ‖z y‖)) *
                  u ⟨insert x Y, Finset.insert_nonempty x Y⟩ *
                  ((∏ y ∈ F \ Y, (1 + ‖z y‖)) *
                    polymerPartitionFunReal u ((F \ Y : Finset X) : Set X)) :=
              add_le_add le_rfl (Finset.sum_le_sum hterm_le)
        _ = (∏ y ∈ G, (1 + ‖z y‖)) * polymerPartitionFunReal u (G : Set X) := htarget_eq.symm

private def finsetSubsetEquivPF {X : Type*} (Λ : Set X) :
    {S : Finset X // (S : Set X) ⊆ Λ} ≃ Finset Λ where
  toFun S := S.1.attach.map ⟨fun x ↦ ⟨x.1, S.2 x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  invFun T := ⟨T.map (Function.Embedding.subtype (· ∈ Λ)), fun _ hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2⟩
  left_inv S := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_map.mp hx with ⟨⟨y, _⟩, hy, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨⟨z, hzS⟩, _, hzy⟩
      have h : z = y := congrArg (Subtype.val : Λ → X) hzy
      exact h ▸ hzS
    · intro hx
      refine Finset.mem_map.mpr ⟨⟨x, S.2 hx⟩, ?_, rfl⟩
      exact Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
  right_inv T := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_map.mp hy with ⟨⟨x, hx⟩, _, hxy⟩
      rcases Finset.mem_map.mp hx with ⟨z, hzT, rfl⟩
      have h : z = y := Subtype.ext (congrArg (Subtype.val : Λ → X) hxy)
      exact h ▸ hzT
    · intro hy
      have hx : y.1 ∈ T.map (Function.Embedding.subtype (· ∈ Λ)) :=
        Finset.mem_map.mpr ⟨y, hy, rfl⟩
      exact Finset.mem_map.mpr ⟨⟨y.1, hx⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

private lemma tendsto_powerset_atTop (α : Type*) :
    Filter.Tendsto (Finset.powerset : Finset α → Finset (Finset α)) Filter.atTop Filter.atTop := by
  classical
  rw [Filter.tendsto_atTop_atTop]
  intro 𝒜
  exact ⟨𝒜.biUnion id, fun T hT s hs ↦
    Finset.mem_powerset.mpr ((Finset.subset_biUnion_of_mem id hs).trans hT)⟩

/-- Infinite-volume polymer factorization (Subsection 2.7, display at line 378, and
Theorem 2.4): under $V(\delta_x) = 0$, $z(x) \ne -1$, and the Gruber-Kunz bound on
$w = \big(\frac{z}{1 + z}\big)^\bullet \varphi \mathbf 1_{\{|\bullet| \ge 2\}}$, on every
simultaneously $|z|$-finite and $r$-finite reference volume $\Lambda \subseteq \mathbb X$,
$Z_\Lambda(z) = \big(\prod_{x \in \Lambda} (1 + z(x))\big) \Xi_\Lambda(w)$ and the subset
sum defining $Z_\Lambda(z)$ converges absolutely. -/
theorem volPartitionFun_eq_tprod_mul_polymerPartitionFun {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (hV0 : ∀ x : X, V (diracConfig x) = 0)
    {z : X → ℂ} (hz1 : ∀ x : X, z x ≠ -1) {r α : X → ℝ} (hp : IsDobrushinPair r α)
    (hGK : ∀ x : X, ∑' P : {P : Polymer X // x ∈ P.1},
      ‖inducedPolymerWeight V z P.1‖ₑ * finsetPow (fun y ↦ ENNReal.ofReal (1 + α y)) P.1.1 ≤
        ENNReal.ofReal (α x))
    {Λ : Set X} (hz_fin : IsWeightFinite (fun x ↦ ‖z x‖) Λ) (hr_fin : IsWeightFinite r Λ) :
    volPartitionFun V z Λ =
      (∏' x : Λ, (1 + z x.1)) *
        polymerPartitionFun (inducedPolymerWeight V z) Λ ∧
      Summable (fun S : {S : Finset X // (S : Set X) ⊆ Λ} ↦
        finsetPow z S.1 * boltzmannFactor V (finsetConfig S.1)) := by
  classical
  let w := inducedPolymerWeight V z
  let liftT : Finset Λ → Finset X := fun T ↦ T.map (Function.Embedding.subtype (· ∈ Λ))
  have hliftT_sub : ∀ T : Finset Λ, (liftT T : Set X) ⊆ Λ := fun T x hx ↦ by
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨y, _, rfl⟩; exact y.2
  have hGK_abs : ∀ x : X, ∑' P : {P : Polymer X // x ∈ P.1},
      ‖(‖w P.1‖ : ℂ)‖ₑ * finsetPow (fun y ↦ ENNReal.ofReal (1 + α y)) P.1.1 ≤
        ENNReal.ofReal (α x) := fun x ↦ by
    refine (tsum_congr fun P ↦ congrArg (· * _) ?_).trans_le (hGK x)
    dsimp only [w]
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), ofReal_norm]
  have hZ_sum : Summable (fun S : {S : Finset X // (S : Set X) ⊆ Λ} ↦
      finsetPow z S.1 * boltzmannFactor V (finsetConfig S.1)) := by
    refine Summable.of_norm (summable_of_sum_le
      (c := (∏' x : Λ, (1 + ‖z x.1‖)) * (∏' x : Λ, (1 + r x.1)))
      (fun _ ↦ norm_nonneg _) fun T ↦ ?_)
    let F : Finset X := T.biUnion Subtype.val
    have hF_sub : (F : Set X) ⊆ Λ := fun x hx ↦ by
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨S, _, hxS⟩; exact S.2 hxS
    have hT_sub : T.image Subtype.val ⊆ F.powerset := fun U hU ↦ by
      rcases Finset.mem_image.mp hU with ⟨S, hST, rfl⟩
      exact Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem Subtype.val hST)
    have hsum_le : ∑ S ∈ T, ‖finsetPow z S.1 * boltzmannFactor V (finsetConfig S.1)‖ ≤
        ∑ U ∈ F.powerset, ‖finsetPow z U * boltzmannFactor V (finsetConfig U)‖ := by
      rw [← Finset.sum_image (f := fun U ↦ ‖finsetPow z U * boltzmannFactor V (finsetConfig U)‖)
        fun _ _ _ _ h ↦ Subtype.ext h]
      exact Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun _ _ _ ↦ norm_nonneg _
    have hprod_z : ∏ x ∈ F, (1 + ‖z x‖) ≤ ∏' x : Λ, (1 + ‖z x.1‖) :=
      hz_fin.prod_one_add_le_tprod hF_sub
    have hprod_r : polymerPartitionFunReal (fun P ↦ ‖w P‖) (F : Set X) ≤
        ∏' x : Λ, (1 + r x.1) := by
      have hre : polymerPartitionFunReal (fun P ↦ ‖w P‖) (F : Set X) ≤
          ‖polymerPartitionFun (fun P ↦ (‖w P‖ : ℂ)) (F : Set X)‖ := by
        rw [polymerPartitionFunReal_def]
        exact Complex.re_le_norm _
      exact hre.trans ((polymerPartitionFun_prod_bounds hp hGK_abs F).2.trans
        (hr_fin.prod_one_add_le_tprod hF_sub))
    exact hsum_le.trans ((volPartitionFun_finset_norm_sum_le hV0 hz1 F).trans
      (mul_le_mul hprod_z hprod_r (polymerPartitionFunReal_nonneg_norm w F)
        (tprod_nonneg fun x ↦ by linarith [hz_fin.nonneg x.2])))
  let Z_term : {S : Finset X // (S : Set X) ⊆ Λ} → ℂ := fun S ↦
    finsetPow z S.1 * boltzmannFactor V (finsetConfig S.1)
  let Z_sub : Finset Λ → ℂ := fun U ↦ Z_term ((finsetSubsetEquivPF Λ).symm U)
  have hZ_sub_sum : Summable Z_sub := (finsetSubsetEquivPF Λ).symm.summable_iff.mpr hZ_sum
  have hlim_Z_pow : Filter.Tendsto (fun T : Finset Λ ↦ ∑ U ∈ T.powerset, Z_sub U)
      Filter.atTop (nhds (∑' U : Finset Λ, Z_sub U)) :=
    hZ_sub_sum.hasSum.comp (tendsto_powerset_atTop Λ)
  have hZ_pow_eq : ∀ T : Finset Λ,
      ∑ U ∈ T.powerset, Z_sub U = volPartitionFun V z (liftT T : Set X) := fun T ↦ by
    rw [hV.volPartitionFun_eq_tsum_finsetPow z (liftT T : Set X)]
    have hts : (∑' S : {S : Finset X // (S : Set X) ⊆ (liftT T : Set X)},
          finsetPow z S.1 * boltzmannFactor V (finsetConfig S.1)) =
        ∑ S : (liftT T).powerset,
          finsetPow z S.1 * boltzmannFactor V (finsetConfig S.1) := by
      let eT : {S : Finset X // (S : Set X) ⊆ (liftT T : Set X)} ≃ (liftT T).powerset :=
        { toFun := fun S ↦ ⟨S.1, Finset.mem_powerset.mpr (Finset.coe_subset.mp S.2)⟩
          invFun := fun S ↦ ⟨S.1, Finset.coe_subset.mpr (Finset.mem_powerset.mp S.2)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      trans ∑' S : (liftT T).powerset, finsetPow z S.1 * boltzmannFactor V (finsetConfig S.1)
      · exact eT.tsum_eq fun S : (liftT T).powerset ↦
          finsetPow z S.1 * boltzmannFactor V (finsetConfig S.1)
      · rw [tsum_fintype]
    rw [hts]
    refine Finset.sum_bij (fun U hU ↦ ⟨liftT U, Finset.mem_powerset.mpr
        (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hU))⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Finset.map_injective _ (congrArg Subtype.val h))
      (fun S _ ↦ by
        have hS_sub : (S.1 : Set X) ⊆ Λ :=
          (Finset.coe_subset.mpr (Finset.mem_powerset.mp S.2)).trans (hliftT_sub T)
        let U := finsetSubsetEquivPF Λ ⟨S.1, hS_sub⟩
        have hlift_U : liftT U = S.1 :=
          congrArg Subtype.val ((finsetSubsetEquivPF Λ).left_inv ⟨S.1, hS_sub⟩)
        have hUT : U ∈ T.powerset := Finset.mem_powerset.mpr (by
          have hm : liftT U ⊆ liftT T := hlift_U ▸ Finset.mem_powerset.mp S.2
          exact Finset.map_subset_map.mp hm)
        exact ⟨U, hUT, Subtype.ext hlift_U⟩)
      fun U _ ↦ rfl
  have hlim_Z_val : ∑' U : Finset Λ, Z_sub U = volPartitionFun V z Λ := by
    rw [hV.volPartitionFun_eq_tsum_finsetPow z Λ]
    exact (finsetSubsetEquivPF Λ).symm.tsum_eq Z_term
  have hlim_Z : Filter.Tendsto (fun T : Finset Λ ↦ volPartitionFun V z (liftT T : Set X))
      Filter.atTop (nhds (volPartitionFun V z Λ)) := by
    rw [← hlim_Z_val]
    exact hlim_Z_pow.congr hZ_pow_eq
  have hlim_prod : Filter.Tendsto (fun T : Finset Λ ↦ ∏ x ∈ liftT T, (1 + z x))
      Filter.atTop (nhds (∏' x : Λ, (1 + z x.1))) := by
    have hhp := hz_fin.multipliable_one_add_complex.hasProd
    exact hhp.congr fun T ↦ by simp [liftT]
  let bT : Finset Λ → (Polymer X →₀ ℕ) → ℂ := fun T n ↦
    configPow (restrictActivity (polymersIn (liftT T : Set X)) w) n /
      (configFactorial n : ℂ) * polymerBoltzmann n
  let bΛ : (Polymer X →₀ ℕ) → ℂ := fun n ↦
    configPow (restrictActivity (polymersIn Λ) w) n / (configFactorial n : ℂ) *
      polymerBoltzmann n
  let bound : (Polymer X →₀ ℕ) → ℝ := fun n ↦
    (configPow (restrictActivity (polymersIn Λ) fun P ↦ (‖w P‖ : ℂ)) n /
      (configFactorial n : ℂ) * polymerBoltzmann n).re
  have hbound_sum : Summable bound :=
    Complex.reCLM.summable (gruber_kunz_summable hp hGK_abs hr_fin).1
  have hconfigPow_norm_real : ∀ (n : Polymer X →₀ ℕ),
      configPow (fun P ↦ (‖w P‖ : ℂ)) n = ((‖configPow w n‖ : ℝ) : ℂ) := fun n ↦ by
    rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod, Complex.norm_prod,
      Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [Complex.norm_pow, Complex.ofReal_pow]
  have hbound_eq : ∀ n : Polymer X →₀ ℕ,
      bound n = if IsSupportedOn n (polymersIn Λ) then ‖bΛ n‖ else 0 := fun n ↦ by
    dsimp only [bound]
    by_cases hgood : IsSimpleConfig n ∧ (n.support : Set (Polymer X)).PairwiseDisjoint Subtype.val
    · have hb1 : polymerBoltzmann n = 1 := by
        rw [polymerBoltzmann_eq_ite]; split_ifs; rfl
      rw [hb1, mul_one]
      by_cases hsup : IsSupportedOn n (polymersIn Λ)
      · simp only [bΛ, hsup, ↓reduceIte, hb1, mul_one]
        rw [show configPow (restrictActivity (polymersIn Λ) fun P ↦ (‖w P‖ : ℂ)) n =
            configPow (fun P ↦ (‖w P‖ : ℂ)) n from by
              rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]
              refine Finset.prod_congr rfl fun P hP ↦ ?_
              rw [restrictActivity_of_mem _ (isSupportedOn_iff.mp hsup P
                (Finsupp.mem_support_iff.mp hP))],
          show configPow (restrictActivity (polymersIn Λ) w) n = configPow w n from by
              rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]
              refine Finset.prod_congr rfl fun P hP ↦ ?_
              rw [restrictActivity_of_mem _ (isSupportedOn_iff.mp hsup P
                (Finsupp.mem_support_iff.mp hP))],
          hconfigPow_norm_real]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re,
          norm_div, Complex.norm_real, Real.norm_natCast]
      · simp only [hsup, ↓reduceIte]
        rw [isSupportedOn_iff] at hsup; push Not at hsup
        obtain ⟨P, hnP, hPΛ⟩ := hsup
        have hpow0 : configPow (restrictActivity (polymersIn Λ) fun P ↦ (‖w P‖ : ℂ)) n = 0 := by
          rw [configPow_def, Finsupp.prod]
          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hnP)
            (by rw [restrictActivity_of_notMem _ hPΛ, zero_pow hnP])
        rw [hpow0, zero_div, Complex.zero_re]
    · have hb0 : polymerBoltzmann n = 0 := by
        rw [polymerBoltzmann_eq_ite]; split_ifs; rfl
      simp [bΛ, hb0]
  have hbound_le : ∀ T : Finset Λ, ∀ n : Polymer X →₀ ℕ, ‖bT T n‖ ≤ bound n := fun T n ↦ by
    rw [hbound_eq n]
    by_cases hsupT : IsSupportedOn n (polymersIn (liftT T : Set X))
    · have hsupΛ : IsSupportedOn n (polymersIn Λ) := isSupportedOn_iff.mpr fun P hP ↦
        mem_polymersIn.mpr ((mem_polymersIn.mp (isSupportedOn_iff.mp hsupT P hP)).trans
          (hliftT_sub T))
      simp only [hsupΛ, ↓reduceIte, bT, bΛ]
      have hpow_eq : configPow (restrictActivity (polymersIn (liftT T : Set X)) w) n =
          configPow (restrictActivity (polymersIn Λ) w) n := by
        rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]
        refine Finset.prod_congr rfl fun P hP ↦ ?_
        have hnP := Finsupp.mem_support_iff.mp hP
        rw [restrictActivity_of_mem _ (isSupportedOn_iff.mp hsupT P hnP),
          restrictActivity_of_mem _ (isSupportedOn_iff.mp hsupΛ P hnP)]
      rw [hpow_eq]
    · rw [isSupportedOn_iff] at hsupT; push Not at hsupT
      obtain ⟨P, hnP, hPT⟩ := hsupT
      have hpow0 : configPow (restrictActivity (polymersIn (liftT T : Set X)) w) n = 0 := by
        rw [configPow_def, Finsupp.prod]
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hnP)
          (by rw [restrictActivity_of_notMem _ hPT, zero_pow hnP])
      have hb0 : bT T n = 0 := by simp [bT, hpow0]
      rw [hb0, norm_zero]
      split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  have hlim_pt : ∀ n : Polymer X →₀ ℕ,
      Filter.Tendsto (fun T : Finset Λ ↦ bT T n) Filter.atTop (nhds (bΛ n)) := fun n ↦ by
    by_cases hsup : IsSupportedOn n (polymersIn Λ)
    · let S₀ : Finset X := n.support.biUnion Subtype.val
      have hS₀_sub : (S₀ : Set X) ⊆ Λ := fun x hx ↦ by
        rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨P, hPn, hxP⟩
        exact mem_polymersIn.mp (isSupportedOn_iff.mp hsup P (Finsupp.mem_support_iff.mp hPn)) hxP
      let T₀ : Finset Λ := finsetSubsetEquivPF Λ ⟨S₀, hS₀_sub⟩
      have hT₀_lift : liftT T₀ = S₀ := by
        dsimp only [liftT, T₀]
        exact congrArg Subtype.val ((finsetSubsetEquivPF Λ).left_inv ⟨S₀, hS₀_sub⟩)
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨T₀, fun T hT ↦ ?_⟩)
      have hsupT : IsSupportedOn n (polymersIn (liftT T : Set X)) :=
        isSupportedOn_iff.mpr fun P hP ↦
        mem_polymersIn.mpr fun x hxP ↦ Finset.mem_coe.mpr <| by
          have hxS₀ : x ∈ liftT T₀ := by
            rw [hT₀_lift]
            exact Finset.mem_biUnion.mpr ⟨P, Finsupp.mem_support_iff.mpr hP, hxP⟩
          exact Finset.map_subset_map.mpr hT hxS₀
      dsimp only [bT, bΛ]
      have hpow_eq : configPow (restrictActivity (polymersIn Λ) w) n =
          configPow (restrictActivity (polymersIn (liftT T : Set X)) w) n := by
        rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]
        refine Finset.prod_congr rfl fun P hP ↦ ?_
        have hnP := Finsupp.mem_support_iff.mp hP
        rw [restrictActivity_of_mem _ (isSupportedOn_iff.mp hsup P hnP),
          restrictActivity_of_mem _ (isSupportedOn_iff.mp hsupT P hnP)]
      rw [hpow_eq]
    · have hzero_Λ : bΛ n = 0 := by
        rw [isSupportedOn_iff] at hsup; push Not at hsup
        obtain ⟨P, hnP, hPΛ⟩ := hsup
        have hpow0 : configPow (restrictActivity (polymersIn Λ) w) n = 0 := by
          rw [configPow_def, Finsupp.prod]
          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hnP)
            (by rw [restrictActivity_of_notMem _ hPΛ, zero_pow hnP])
        simp [bΛ, hpow0]
      have hzero_T : ∀ T : Finset Λ, bT T n = 0 := fun T ↦ by
        have hsupT : ¬ IsSupportedOn n (polymersIn (liftT T : Set X)) := fun h ↦
          hsup (isSupportedOn_iff.mpr fun P hP ↦
            mem_polymersIn.mpr ((mem_polymersIn.mp (isSupportedOn_iff.mp h P hP)).trans
              (hliftT_sub T)))
        rw [isSupportedOn_iff] at hsupT; push Not at hsupT
        obtain ⟨P, hnP, hPT⟩ := hsupT
        have hpow0 : configPow (restrictActivity (polymersIn (liftT T : Set X)) w) n = 0 := by
          rw [configPow_def, Finsupp.prod]
          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hnP)
            (by rw [restrictActivity_of_notMem _ hPT, zero_pow hnP])
        simp [bT, hpow0]
      rw [hzero_Λ]
      exact tendsto_const_nhds.congr fun T ↦ (hzero_T T).symm
  have hlim_Ξ : Filter.Tendsto (fun T : Finset Λ ↦ polymerPartitionFun w (liftT T : Set X))
      Filter.atTop (nhds (polymerPartitionFun w Λ)) := by
    have ht := tendsto_tsum_of_dominated_convergence hbound_sum hlim_pt
      (Filter.Eventually.of_forall hbound_le)
    refine (ht.congr fun T ↦ ?_).trans_eq (congrArg nhds ?_)
    · rw [polymerPartitionFun_def, volPartitionFun_def, partitionFun_def, poissonEval_def]
      exact tsum_congr fun n ↦ by rw [← polymerBoltzmann_def]
    · rw [polymerPartitionFun_def, volPartitionFun_def, partitionFun_def, poissonEval_def]
      exact tsum_congr fun n ↦ by rw [← polymerBoltzmann_def]
  have hlim_rhs : Filter.Tendsto
      (fun T : Finset Λ ↦ (∏ x ∈ liftT T, (1 + z x)) * polymerPartitionFun w (liftT T : Set X))
      Filter.atTop (nhds ((∏' x : Λ, (1 + z x.1)) * polymerPartitionFun w Λ)) :=
    hlim_prod.mul hlim_Ξ
  have hlim_rhs' : Filter.Tendsto (fun T : Finset Λ ↦ volPartitionFun V z (liftT T : Set X))
      Filter.atTop (nhds ((∏' x : Λ, (1 + z x.1)) * polymerPartitionFun w Λ)) :=
    hlim_rhs.congr fun T ↦ (volPartitionFun_finset_eq_prod_mul_polymerPartitionFun hV hV0 hz1
      (liftT T)).symm
  exact ⟨tendsto_nhds_unique hlim_Z hlim_rhs', hZ_sum⟩

end Papers.arxiv_2606_29404
