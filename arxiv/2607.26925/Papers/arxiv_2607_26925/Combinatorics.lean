module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eros De Simone, Giuseppe Bifulco, Lorenza
   Di Mauro, Antonio Policicchio, Raoul Heese, "Sparse Quantum Voxel Encoding for
   Readout-Efficient Molecular Geometry Reconstruction on NISQ Devices", arXiv:2607.26925,
   https://arxiv.org/abs/2607.26925. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2607_26925.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Configuration Counts for Molecular Voxelization

Formalization of the molecular configuration space cardinalities from
*Sparse Quantum Voxel Encoding for Readout-Efficient Molecular Geometry Reconstruction on NISQ
Devices* (`arXiv:2607.26925`), Section 3.1 and Appendix A.

## Main definitions

* `OrderedVoxelConfig V T A`: feasible ordered `A`-atom configurations where distinct atoms
  occupy distinct voxels (`\hat{\mathcal{C}}`).
* `UnorderedVoxelConfig V T A`: feasible unordered distinguishable `A`-atom configurations
  `M^* ⊆ Fin (V³ T)` (`\hat{\mathcal{C}}'`).
* `FixedCompVoxelConfig V T A m`: feasible unordered configurations with fixed chemical
  composition `m : Fin T → ℕ` (`\hat{\mathcal{C}}''`).
* `orderedConfigCount`, `unorderedConfigCount`, `fixedCompConfigCount`: closed-form counts
  `\hat{C}`, `\hat{C}'`, and `\hat{C}''`.

## Main results

* `card_unconstrained_configs`: `|C^A| = (V³ T)^A` (`main.tex`, Section 3.1).
* `card_orderedVoxelConfig`: `|\hat{\mathcal{C}}| = \hat{C} = \prod_{a=1}^A (C - (a - 1) T)`
  (`main.tex`, Eq. (7) `\label{eq:hatC}`).
* `card_unorderedVoxelConfig`: `|\hat{\mathcal{C}}'| = \hat{C}' = \binom{V³}{A} T^A`
  (`main.tex`, Appendix A, Eq. (14) `\label{eq:hatCp}`).
* `orderedConfigCount_eq_factorial_mul_unordered`, `unorderedConfigCount_le_orderedConfigCount`:
  `\hat{C} = A! \hat{C}'` and `\hat{C}' ≤ \hat{C}` (`main.tex`, Appendix A).
* `card_fixedCompVoxelConfig`, `fixedCompConfigCount_le_unorderedConfigCount`:
  `|\hat{\mathcal{C}}''| = \hat{C}'' = \binom{V³}{m_1, ..., m_T, V³ - A} ≤ \hat{C}'`
  (`main.tex`, Appendix A, Eq. (15) `\label{eq:hatCpp}`).
* `sum_fixedCompConfigCount_eq_unordered`: summing `\hat{C}''` over all compositions `m` with
  `∑ τ, m τ = A` recovers `\hat{C}'`.
-/

public section

namespace Papers.arxiv_2607_26925

open Finset

/-- Total number of unconstrained ordered `A`-atom configurations is `C^A = (V³ T)^A`
(`main.tex`, Section 3.1). -/
theorem card_unconstrained_configs (V T A : ℕ) :
    Fintype.card (Fin A → Fin (V ^ 3 * T)) = (V ^ 3 * T) ^ A := by
  simp

/-! ### Feasible Ordered Configurations (`\hat{\mathcal{C}}`) -/

/-- A feasible ordered `A`-atom voxelized configuration in which distinct atoms occupy distinct
voxels (`main.tex`, Section 3.1 `\label{eq:hatC}`). -/
@[ext]
structure OrderedVoxelConfig (V T A : ℕ) where
  /-- Linear voxel index `v_a ∈ Fin (V³)` of each atom. -/
  voxel : Fin A → Fin (V ^ 3)
  /-- Chemical species index `τ_a ∈ Fin T` of each atom. -/
  atomType : Fin A → Fin T
  /-- Collision-free constraint: distinct atoms occupy distinct voxels. -/
  voxel_injective : Function.Injective voxel

/-- Equivalence between `OrderedVoxelConfig V T A` and pairs of a voxel embedding and an
atom-type assignment. -/
def orderedVoxelConfigEquiv (V T A : ℕ) :
    OrderedVoxelConfig V T A ≃ (Fin A ↪ Fin (V ^ 3)) × (Fin A → Fin T) where
  toFun cfg := (⟨cfg.voxel, cfg.voxel_injective⟩, cfg.atomType)
  invFun p := ⟨p.1, p.2, p.1.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `Fintype` instance on `OrderedVoxelConfig V T A`. -/
noncomputable instance instFintypeOrderedVoxelConfig (V T A : ℕ) :
    Fintype (OrderedVoxelConfig V T A) :=
  Fintype.ofEquiv _ (orderedVoxelConfigEquiv V T A).symm

/-- Closed-form count of feasible ordered configurations (`main.tex`, Eq. (7) `\label{eq:hatC}`):
`\hat{C} = ∏_{a=0}^{A-1} (V³ T - a T)`. -/
def orderedConfigCount (V T A : ℕ) : ℕ :=
  ∏ a ∈ Finset.range A, (V ^ 3 * T - a * T)

/-- Closed-form identity `\hat{C} = (V³)^{\underline{A}} * T^A`. -/
theorem orderedConfigCount_eq_descFactorial_mul_pow (V T A : ℕ) :
    orderedConfigCount V T A = (V ^ 3).descFactorial A * T ^ A := by
  unfold orderedConfigCount
  induction A with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, pow_succ, ← Nat.sub_mul]
    ring

/-- Exact cardinality of feasible ordered configurations (`main.tex`, Eq. (7) `\label{eq:hatC}`):
`|\hat{\mathcal{C}}| = \hat{C} = ∏_{a=1}^A (C - (a - 1) T)`. -/
theorem card_orderedVoxelConfig (V T A : ℕ) :
    Fintype.card (OrderedVoxelConfig V T A) = orderedConfigCount V T A := by
  rw [Fintype.card_congr (orderedVoxelConfigEquiv V T A), Fintype.card_prod,
    Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, orderedConfigCount_eq_descFactorial_mul_pow]

/-- Feasible ordered configurations form a subset of all `C^A` ordered configurations:
`\hat{C} ≤ (V³ T)^A`. -/
theorem orderedConfigCount_le_total (V T A : ℕ) :
    orderedConfigCount V T A ≤ (V ^ 3 * T) ^ A := by
  unfold orderedConfigCount
  calc
    ∏ a ∈ Finset.range A, (V ^ 3 * T - a * T)
      ≤ ∏ _ ∈ Finset.range A, (V ^ 3 * T) :=
        Finset.prod_le_prod fun _ _ ↦ Nat.sub_le _ _
    _ = (V ^ 3 * T) ^ A := by simp

/-! ### Feasible Unordered Configurations (`\hat{\mathcal{C}}'`) -/

/-- A feasible unordered `A`-atom voxelized configuration `M^* ⊆ Fin (V³ T)` with distinct voxel
coordinates (`main.tex`, Eq. (8) `\label{eq:Menc}` and Appendix A `\label{eq:hatCp}`). -/
@[ext]
structure UnorderedVoxelConfig (V T A : ℕ) where
  /-- Set of combined atom indices `M^* ⊆ Fin (V³ T)`. -/
  configs : Finset (Fin (V ^ 3 * T))
  /-- Exact atom count `|M^*| = A`. -/
  card_eq : configs.card = A
  /-- Collision-free constraint: distinct elements of `M^*` have distinct voxels. -/
  distinct_voxels :
    Set.InjOn (fun c ↦ ((combinedIndexEquiv V T).symm c).1) (configs : Set (Fin (V ^ 3 * T)))

/-- Equivalence between `UnorderedVoxelConfig V T A` and a subtype of `Finset (Fin (V³ T))`. -/
def unorderedVoxelConfigSubtypeEquiv (V T A : ℕ) :
    UnorderedVoxelConfig V T A ≃
      { s : Finset (Fin (V ^ 3 * T)) //
        s.card = A ∧
        Set.InjOn (fun c ↦ ((combinedIndexEquiv V T).symm c).1) (s : Set (Fin (V ^ 3 * T))) } where
  toFun U := ⟨U.configs, U.card_eq, U.distinct_voxels⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `Fintype` instance on `UnorderedVoxelConfig V T A`. -/
noncomputable instance instFintypeUnorderedVoxelConfig (V T A : ℕ) :
    Fintype (UnorderedVoxelConfig V T A) :=
  Fintype.ofEquiv _ (unorderedVoxelConfigSubtypeEquiv V T A).symm

/-- Closed-form count of unordered distinguishable collision-free configurations
(`main.tex`, Appendix A, Eq. (14) `\label{eq:hatCp}`): `\hat{C}' = \binom{V³}{A} T^A`. -/
def unorderedConfigCount (V T A : ℕ) : ℕ :=
  (V ^ 3).choose A * T ^ A

/-- Occupied voxel set `voxelsOf U ⊆ Fin (V³)` of an unordered configuration `U`. -/
private def voxelsOf {V T A : ℕ} (U : UnorderedVoxelConfig V T A) : Finset (Fin (V ^ 3)) :=
  U.configs.image fun c ↦ ((combinedIndexEquiv V T).symm c).1

/-- For a fixed `A`-element voxel subset `S ⊆ Fin (V³)`, the unordered configurations occupying
exactly `S` are in bijection with atom-type maps `S → Fin T`. -/
private noncomputable def unorderedFiberEquiv {V T A : ℕ} (S : Finset (Fin (V ^ 3)))
    (hS : S.card = A) :
    { U : UnorderedVoxelConfig V T A // voxelsOf U = S } ≃ (S → Fin T) := by
  classical
  let mkCfg : (S → Fin T) → { U : UnorderedVoxelConfig V T A // voxelsOf U = S } := fun f ↦
    let g : S → Fin (V ^ 3 * T) := fun v ↦ combinedIndexEquiv V T (v.1, f v)
    have hinj : Function.Injective g := by
      intro v₁ v₂ h
      exact Subtype.ext (congrArg Prod.fst ((combinedIndexEquiv V T).injective h))
    let cfgs : Finset (Fin (V ^ 3 * T)) := S.attach.image g
    have hcard : cfgs.card = A := by
      rw [Finset.card_image_of_injective S.attach hinj, Finset.card_attach, hS]
    have hdis : Set.InjOn (fun c ↦ ((combinedIndexEquiv V T).symm c).1)
        (cfgs : Set (Fin (V ^ 3 * T))) := by
      intro c₁ hc₁ c₂ hc₂ hEq
      rcases Finset.mem_image.mp hc₁ with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨v₂, _, rfl⟩
      simp only [g, Equiv.symm_apply_apply] at hEq
      rw [Subtype.ext hEq]
    have hvox : voxelsOf ⟨cfgs, hcard, hdis⟩ = S := by
      ext v
      simp only [voxelsOf, cfgs, g, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        simpa using hw
      · intro hv
        exact ⟨combinedIndexEquiv V T (v, f ⟨v, hv⟩), ⟨v, hv, rfl⟩, by simp⟩
    ⟨⟨cfgs, hcard, hdis⟩, hvox⟩
  refine
    { toFun := fun ⟨U, hU⟩ v ↦
        have hv : v.1 ∈ voxelsOf U := hU.symm ▸ v.2
        ((combinedIndexEquiv V T).symm (Finset.mem_image.mp hv).choose).2
      invFun := mkCfg
      left_inv := fun ⟨U, hU⟩ ↦ by
        apply Subtype.ext
        apply UnorderedVoxelConfig.ext
        ext c
        simp only [mkCfg, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨v, hvS, rfl⟩
          have hv : v ∈ voxelsOf U := hU.symm ▸ hvS
          have hchoose := (Finset.mem_image.mp hv).choose_spec
          have hpair : (v, ((combinedIndexEquiv V T).symm (Finset.mem_image.mp hv).choose).2) =
              (combinedIndexEquiv V T).symm (Finset.mem_image.mp hv).choose :=
            Prod.ext hchoose.2.symm rfl
          rw [hpair, Equiv.apply_symm_apply]
          exact hchoose.1
        · intro hc
          have hvU : ((combinedIndexEquiv V T).symm c).1 ∈ voxelsOf U :=
            Finset.mem_image_of_mem _ hc
          have hvS : ((combinedIndexEquiv V T).symm c).1 ∈ S := hU ▸ hvU
          refine ⟨((combinedIndexEquiv V T).symm c).1, hvS, ?_⟩
          have hv' : ((combinedIndexEquiv V T).symm c).1 ∈ voxelsOf U := hU.symm ▸ hvS
          have hchoose := (Finset.mem_image.mp hv').choose_spec
          have heq : (Finset.mem_image.mp hv').choose = c :=
            U.distinct_voxels hchoose.1 hc hchoose.2
          rw [heq]
          exact (combinedIndexEquiv V T).apply_symm_apply c
      right_inv := fun f ↦ by
        funext v
        dsimp only [mkCfg]
        have hex : ∃ c ∈ S.attach.image (fun w : S ↦ combinedIndexEquiv V T (w.1, f w)),
            ((combinedIndexEquiv V T).symm c).1 = v.1 :=
          ⟨combinedIndexEquiv V T (v.1, f v),
            Finset.mem_image.mpr ⟨v, Finset.mem_attach _ _, rfl⟩, by simp⟩
        have hchoose := hex.choose_spec
        rcases Finset.mem_image.mp hchoose.1 with ⟨w, _, hw⟩
        have hwv : w = v := by
          have h1 := hchoose.2
          rw [← hw, Equiv.symm_apply_apply] at h1
          exact Subtype.ext h1
        change ((combinedIndexEquiv V T).symm hex.choose).2 = f v
        rw [← hw, Equiv.symm_apply_apply, hwv] }

/-- Exact cardinality of feasible unordered configurations (`main.tex`, Appendix A, Eq. (14)):
`|\hat{\mathcal{C}}'| = \hat{C}' = \binom{V³}{A} T^A`. -/
theorem card_unorderedVoxelConfig (V T A : ℕ) :
    Fintype.card (UnorderedVoxelConfig V T A) = unorderedConfigCount V T A := by
  classical
  have hmaps : ∀ U ∈ (Finset.univ : Finset (UnorderedVoxelConfig V T A)),
      voxelsOf U ∈ Finset.powersetCard A (Finset.univ : Finset (Fin (V ^ 3))) := by
    intro U _
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [voxelsOf, Finset.card_image_of_injOn U.distinct_voxels, U.card_eq]
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ S ∈ Finset.powersetCard A (Finset.univ : Finset (Fin (V ^ 3))),
      (Finset.univ.filter fun U : UnorderedVoxelConfig V T A ↦ voxelsOf U = S).card = T ^ A := by
    intro S hS
    have hScard : S.card = A := (Finset.mem_powersetCard.mp hS).2
    rw [← Fintype.card_subtype]
    rw [Fintype.card_congr (unorderedFiberEquiv S hScard), Fintype.card_fun, Fintype.card_coe,
      hScard, Fintype.card_fin]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  rfl

/-- Exact factorial relation between ordered and unordered configuration counts
(`main.tex`, Appendix A): `\hat{C} = A! \hat{C}'`. -/
theorem orderedConfigCount_eq_factorial_mul_unordered (V T A : ℕ) :
    orderedConfigCount V T A = A.factorial * unorderedConfigCount V T A := by
  rw [orderedConfigCount_eq_descFactorial_mul_pow, unorderedConfigCount,
    Nat.descFactorial_eq_factorial_mul_choose]
  ring

/-- Unordered configurations never outnumber ordered configurations
(`main.tex`, Appendix A): `\hat{C}' ≤ \hat{C}`. -/
theorem unorderedConfigCount_le_orderedConfigCount (V T A : ℕ) :
    unorderedConfigCount V T A ≤ orderedConfigCount V T A := by
  rw [orderedConfigCount_eq_factorial_mul_unordered]
  exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos A)

/-! ### Fixed-Composition Configurations (`\hat{\mathcal{C}}''`) -/

/-- A feasible unordered `A`-atom voxelized configuration with fixed atomic composition
`m : Fin T → ℕ` (`main.tex`, Appendix A, Eq. (15) `\label{eq:hatCpp}`). -/
@[ext]
structure FixedCompVoxelConfig (V T A : ℕ) (m : Fin T → ℕ) extends
    UnorderedVoxelConfig V T A where
  /-- Exactly `m τ` atoms in the configuration have chemical species `τ`. -/
  count_type : ∀ τ : Fin T,
    (configs.filter fun c ↦ ((combinedIndexEquiv V T).symm c).2 = τ).card = m τ

/-- Equivalence of `FixedCompVoxelConfig V T A m` with a subtype of `UnorderedVoxelConfig V T A`. -/
def fixedCompVoxelConfigSubtypeEquiv (V T A : ℕ) (m : Fin T → ℕ) :
    FixedCompVoxelConfig V T A m ≃
      { U : UnorderedVoxelConfig V T A //
        ∀ τ : Fin T,
          (U.configs.filter fun c ↦ ((combinedIndexEquiv V T).symm c).2 = τ).card = m τ } where
  toFun cfg := ⟨cfg.toUnorderedVoxelConfig, cfg.count_type⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `Fintype` instance on `FixedCompVoxelConfig V T A m`. -/
noncomputable instance instFintypeFixedCompVoxelConfig (V T A : ℕ) (m : Fin T → ℕ) :
    Fintype (FixedCompVoxelConfig V T A m) :=
  Fintype.ofEquiv _ (fixedCompVoxelConfigSubtypeEquiv V T A m).symm

/-- Closed-form count of fixed-composition collision-free configurations
(`main.tex`, Appendix A, Eq. (15) `\label{eq:hatCpp}`):
`\hat{C}'' = \binom{V³}{m_1, ..., m_T, V³ - A}` via `Nat.multinomial`. -/
def fixedCompConfigCount (V T A : ℕ) (m : Fin T → ℕ) : ℕ :=
  Nat.multinomial Finset.univ (Fin.snoc (α := fun _ ↦ ℕ) m (V ^ 3 - A))

/-- Helper: for a fixed subset `A ⊆ U` of size `k b`, maps `U → insert b S` with prescribed fiber
counts `k` whose `b`-fiber equals `A` biject with maps `(U \ A) → S` with fiber counts `k`. -/
private noncomputable def fiberStepEquiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    {U : Finset α} {S : Finset β} {b : β} (hb : b ∉ S) (k : β → ℕ)
    {A : Finset α} (hAU : A ⊆ U) (hAcard : A.card = k b) :
    { f : { f : U → (insert b S : Finset β) //
            ∀ y : (insert b S : Finset β),
              (Finset.univ.filter fun u : U ↦ f u = y).card = k y } //
      (Finset.univ.filter fun u : U ↦ f.1 u = ⟨b, Finset.mem_insert_self b S⟩).map
        ⟨Subtype.val, Subtype.val_injective⟩ = A } ≃
    { g : (U \ A : Finset α) → S //
      ∀ y : S, (Finset.univ.filter fun u : (U \ A : Finset α) ↦ g u = y).card = k y } := by
  classical
  let b' : (insert b S : Finset β) := ⟨b, Finset.mem_insert_self b S⟩
  refine
    { toFun := fun ⟨⟨f, hf⟩, hfibA⟩ ↦
        have hg_mem : ∀ u : (U \ A : Finset α),
            (f ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩).1 ∈ S := by
          intro u
          have hu_notA : u.1 ∉ A := (Finset.mem_sdiff.mp u.2).2
          rcases Finset.mem_insert.mp (f ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩).2 with hEq | hInS
          · exfalso
            apply hu_notA
            have hx : u.1 ∈ (Finset.univ.filter fun w : U ↦ f w = b').map
                ⟨Subtype.val, Subtype.val_injective⟩ :=
              Finset.mem_map.mpr ⟨⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hEq⟩, rfl⟩
            exact hfibA ▸ hx
          · exact hInS
        let g : (U \ A : Finset α) → S := fun u ↦
          ⟨(f ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩).1, hg_mem u⟩
        have hg_fiber : ∀ y : S,
            (Finset.univ.filter fun u : (U \ A : Finset α) ↦ g u = y).card = k y := by
          intro y
          let y' : (insert b S : Finset β) := ⟨y.1, Finset.mem_insert_of_mem y.2⟩
          have hy_ne : y.1 ≠ b := fun hEq ↦ hb (hEq ▸ y.2)
          have hbi : (Finset.univ.filter fun u : (U \ A : Finset α) ↦ g u = y).card =
              (Finset.univ.filter fun u : U ↦ f u = y').card := by
            refine Finset.card_bij (fun u _ ↦ ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩) ?_ ?_ ?_
            · intro u hu
              have hgu : (g u).1 = y.1 := congrArg (fun x : S ↦ x.1) (Finset.mem_filter.mp hu).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hgu⟩
            · intro u₁ _ u₂ _ hEq
              exact Subtype.ext (congrArg (fun x : U ↦ x.1) hEq)
            · intro u hu
              have hfu : f u = y' := (Finset.mem_filter.mp hu).2
              have hu_notA : u.1 ∉ A := by
                rw [← hfibA]
                intro hmem
                rcases Finset.mem_map.mp hmem with ⟨v, hv, hvEq⟩
                have huv : v = u := Subtype.ext hvEq
                have hfv : f u = b' := huv ▸ (Finset.mem_filter.mp hv).2
                rw [hfu] at hfv
                exact hy_ne (congrArg (fun x : (insert b S : Finset β) ↦ x.1) hfv)
              refine ⟨⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu_notA⟩⟩, ?_, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Subtype.ext (congrArg (fun x : (insert b S : Finset β) ↦ x.1) hfu)⟩
          rw [hbi]
          exact hf y'
        ⟨g, hg_fiber⟩
      invFun := fun ⟨g, hg⟩ ↦
        let f : U → (insert b S : Finset β) := fun u ↦
          if hu : u.1 ∈ A then b'
          else
            let y := g ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩
            ⟨y.1, Finset.mem_insert_of_mem y.2⟩
        have hfibA : (Finset.univ.filter fun u : U ↦ f u = b').map
            ⟨Subtype.val, Subtype.val_injective⟩ = A := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨u, hu, rfl⟩
            by_contra huA
            simp only [f, huA, ↓reduceDIte] at hu
            have hval : (g ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, huA⟩⟩).1 = b :=
              congrArg (fun z : (insert b S : Finset β) ↦ z.1) hu
            exact hb (hval ▸ (g ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, huA⟩⟩).2)
          · intro hx
            exact ⟨⟨x, hAU hx⟩, by simp [f, hx], rfl⟩
        have hf : ∀ y : (insert b S : Finset β),
            (Finset.univ.filter fun u : U ↦ f u = y).card = k y := by
          intro y
          rcases Finset.mem_insert.mp y.2 with hEq | hInS
          · have hy : y = b' := Subtype.ext hEq
            rw [hy, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hfibA, hAcard]
          · have hy_ne : y.1 ≠ b := fun hEq ↦ hb (hEq ▸ hInS)
            have hbi : (Finset.univ.filter fun u : U ↦ f u = y).card =
                (Finset.univ.filter fun u : (U \ A : Finset α) ↦ g u = ⟨y.1, hInS⟩).card := by
              refine Finset.card_bij (fun u hu ↦
                ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, by
                  intro huA
                  have hfu := (Finset.mem_filter.mp hu).2
                  simp only [f, huA, ↓reduceDIte] at hfu
                  exact hy_ne
                    (congrArg (fun z : (insert b S : Finset β) ↦ z.1) hfu).symm⟩⟩) ?_ ?_ ?_
              · intro u hu
                have hfu := (Finset.mem_filter.mp hu).2
                have huA : u.1 ∉ A := by
                  intro hA'
                  simp only [f, hA', ↓reduceDIte] at hfu
                  exact hy_ne (congrArg (fun z : (insert b S : Finset β) ↦ z.1) hfu).symm
                simp only [f, huA, ↓reduceDIte] at hfu
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Subtype.ext (congrArg (fun z : (insert b S : Finset β) ↦ z.1) hfu)⟩
              · intro u₁ _ u₂ _ hEq'
                exact Subtype.ext (congrArg (fun x : (U \ A : Finset α) ↦ x.1) hEq')
              · intro u hu
                have hgu : (g u).1 = y.1 := congrArg (fun x : S ↦ x.1) (Finset.mem_filter.mp hu).2
                have huA : u.1 ∉ A := (Finset.mem_sdiff.mp u.2).2
                refine ⟨⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩, ?_, Subtype.ext rfl⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp only [f, huA, ↓reduceDIte]
                exact Subtype.ext hgu
            rw [hbi]
            exact hg ⟨y.1, hInS⟩
        ⟨⟨f, hf⟩, hfibA⟩
      left_inv := fun ⟨⟨f, hf⟩, hfibA⟩ ↦ by
        apply Subtype.ext
        apply Subtype.ext
        funext u
        by_cases hu : u.1 ∈ A
        · rw [← hfibA] at hu
          rcases Finset.mem_map.mp hu with ⟨v, hv, hvEq⟩
          have huv : v = u := Subtype.ext hvEq
          have hfu : f u = b' := huv ▸ (Finset.mem_filter.mp hv).2
          have hu' : u.1 ∈ A := hfibA ▸ Finset.mem_map.mpr ⟨u,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu⟩, rfl⟩
          simp [hu', hfu, b']
        · simp [hu]
      right_inv := fun ⟨g, hg⟩ ↦ by
        apply Subtype.ext
        funext u
        have huA : u.1 ∉ A := (Finset.mem_sdiff.mp u.2).2
        apply Subtype.ext
        simp [huA] }

/-- Helper: counting functions `f : U → S` with prescribed fiber cardinalities `k : β → ℕ`
whose sum over `S` equals `U.card` equals `Nat.multinomial S k`. -/
private theorem card_fiber_maps {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset β) (k : β → ℕ) :
    ∀ (U : Finset α), ∑ b ∈ S, k b = U.card →
      Fintype.card { f : U → S // ∀ b : S, (Finset.univ.filter fun u : U ↦ f u = b).card = k b } =
        Nat.multinomial S k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro U hsum
    simp only [Finset.sum_empty, Nat.multinomial_empty] at hsum ⊢
    have hU : U = ∅ := Finset.card_eq_zero.mp hsum.symm
    subst hU
    have : Unique { f : (∅ : Finset α) → (∅ : Finset β) //
        ∀ b : (∅ : Finset β),
          (Finset.univ.filter fun u : (∅ : Finset α) ↦ f u = b).card = k b } :=
      ⟨⟨⟨fun u ↦ (Finset.notMem_empty u.1 u.2).elim,
        fun b ↦ (Finset.notMem_empty b.1 b.2).elim⟩⟩,
        fun ⟨f, _⟩ ↦ Subtype.ext <| funext fun u ↦ (Finset.notMem_empty u.1 u.2).elim⟩
    exact Fintype.card_unique
  | @insert b S hb ih =>
    intro U hsum
    rw [Finset.sum_insert hb] at hsum
    rw [Nat.multinomial_insert hb]
    have hcard_eq : U.card = k b + ∑ i ∈ S, k i := hsum.symm
    let proj : { f : U → (insert b S : Finset β) //
        ∀ y : (insert b S : Finset β),
          (Finset.univ.filter fun u : U ↦ f u = y).card = k y } → Finset α :=
      fun f ↦ (Finset.univ.filter fun u : U ↦ f.1 u = ⟨b, Finset.mem_insert_self b S⟩).map
        ⟨Subtype.val, Subtype.val_injective⟩
    have hmaps : ∀ f ∈ (Finset.univ : Finset _), proj f ∈ U.powersetCard (k b) := by
      intro f _
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
        exact u.2
      · rw [Finset.card_map]
        exact f.2 ⟨b, Finset.mem_insert_self b S⟩
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ A ∈ U.powersetCard (k b),
        (Finset.univ.filter fun f ↦ proj f = A).card = Nat.multinomial S k := by
      intro A hAP
      have hAU : A ⊆ U := (Finset.mem_powersetCard.mp hAP).1
      have hAcard : A.card = k b := (Finset.mem_powersetCard.mp hAP).2
      rw [← Fintype.card_subtype]
      rw [Fintype.card_congr (fiberStepEquiv hb k hAU hAcard)]
      apply ih (U \ A)
      rw [Finset.card_sdiff_of_subset hAU, hAcard, hcard_eq]
      omega
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      hcard_eq]

/-- Specialization of `card_fiber_maps` to full finite types `α → β`. -/
private theorem card_fiber_maps_fintype {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (k : β → ℕ) (hsum : ∑ b : β, k b = Fintype.card α) :
    Fintype.card { g : α → β // ∀ b : β, (Finset.univ.filter fun a : α ↦ g a = b).card = k b } =
      Nat.multinomial Finset.univ k := by
  classical
  let U : Finset α := Finset.univ
  let S : Finset β := Finset.univ
  let e : { g : α → β // ∀ b : β, (Finset.univ.filter fun a : α ↦ g a = b).card = k b } ≃
      { f : U → S // ∀ b : S, (Finset.univ.filter fun u : U ↦ f u = b).card = k b.1 } :=
    { toFun := fun ⟨g, hg⟩ ↦
        ⟨fun u ↦ ⟨g u.1, Finset.mem_univ _⟩, fun b ↦ by
          have hbi : (Finset.univ.filter fun u : U ↦
              (⟨g u.1, Finset.mem_univ _⟩ : S) = b).card =
              (Finset.univ.filter fun a : α ↦ g a = b.1).card := by
            refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
            · intro u hu
              have h := congrArg (fun x : S ↦ x.1) (Finset.mem_filter.mp hu).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            · intro u₁ _ u₂ _ hEq
              exact Subtype.ext hEq
            · intro a ha
              have h := (Finset.mem_filter.mp ha).2
              exact ⟨⟨a, Finset.mem_univ _⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext h⟩, rfl⟩
          rw [hbi]
          exact hg b.1⟩
      invFun := fun ⟨f, hf⟩ ↦
        ⟨fun a ↦ (f ⟨a, Finset.mem_univ _⟩).1, fun b ↦ by
          have hbi : (Finset.univ.filter fun a : α ↦ (f ⟨a, Finset.mem_univ _⟩).1 = b).card =
              (Finset.univ.filter fun u : U ↦ f u = ⟨b, Finset.mem_univ _⟩).card := by
            refine Finset.card_bij (fun a _ ↦ ⟨a, Finset.mem_univ _⟩) ?_ ?_ ?_
            · intro a ha
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Subtype.ext (Finset.mem_filter.mp ha).2⟩
            · intro a₁ _ a₂ _ hEq
              exact congrArg (fun x : U ↦ x.1) hEq
            · intro u hu
              have h := congrArg (fun x : S ↦ x.1) (Finset.mem_filter.mp hu).2
              exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Subtype.ext rfl⟩
          rw [hbi]
          exact hf ⟨b, Finset.mem_univ _⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ by
        apply Subtype.ext
        funext u
        exact Subtype.ext rfl }
  rw [Fintype.card_congr e]
  exact card_fiber_maps S k U (by simpa [U, S] using hsum)

/-- Direct bijection between `FixedCompVoxelConfig V T A m` and voxel labelings
`g : Fin (V³) → Fin (T + 1)` whose fiber counts equal `Fin.snoc m (V³ - A)`. -/
private noncomputable def fixedCompLabelEquiv (V T A : ℕ) (m : Fin T → ℕ) (hA : A ≤ V ^ 3) :
    FixedCompVoxelConfig V T A m ≃
      { g : Fin (V ^ 3) → Fin (T + 1) //
        ∀ j : Fin (T + 1),
          (Finset.univ.filter fun v : Fin (V ^ 3) ↦ g v = j).card =
            Fin.snoc (α := fun _ ↦ ℕ) m (V ^ 3 - A) j } := by
  classical
  refine
    { toFun := fun cfg ↦
        let g : Fin (V ^ 3) → Fin (T + 1) := fun v ↦
          if hv : ∃ c ∈ cfg.configs, ((combinedIndexEquiv V T).symm c).1 = v then
            ((combinedIndexEquiv V T).symm hv.choose).2.castSucc
          else Fin.last T
        have hfib : ∀ j : Fin (T + 1),
            (Finset.univ.filter fun v : Fin (V ^ 3) ↦ g v = j).card =
              Fin.snoc (α := fun _ ↦ ℕ) m (V ^ 3 - A) j := by
          intro j
          refine Fin.lastCases ?_ ?_ j
          · rw [Fin.snoc_last]
            have heq : (Finset.univ.filter fun v : Fin (V ^ 3) ↦ g v = Fin.last T) =
                Finset.univ \ voxelsOf cfg.toUnorderedVoxelConfig := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
                voxelsOf, Finset.mem_image]
              by_cases hv : ∃ c ∈ cfg.configs, ((combinedIndexEquiv V T).symm c).1 = v
              · simp [g, hv, (Fin.castSucc_lt_last _).ne]
              · simp [g, hv]
            rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, voxelsOf, Finset.card_image_of_injOn cfg.distinct_voxels,
              cfg.card_eq]
          · intro τ
            rw [Fin.snoc_castSucc, ← cfg.count_type τ]
            refine Finset.card_bij (fun v _ ↦ combinedIndexEquiv V T (v, τ)) ?_ ?_ ?_
            · intro v hv
              have hgv := (Finset.mem_filter.mp hv).2
              have hex : ∃ c ∈ cfg.configs, ((combinedIndexEquiv V T).symm c).1 = v := by
                by_contra hnot
                simp only [g, hnot, ↓reduceDIte] at hgv
                exact (Fin.castSucc_lt_last τ).ne' hgv
              simp only [g, hex, ↓reduceDIte] at hgv
              have hτ : ((combinedIndexEquiv V T).symm hex.choose).2 = τ :=
                Fin.castSucc_injective T hgv
              have hpair : (v, τ) = (combinedIndexEquiv V T).symm hex.choose :=
                Prod.ext hex.choose_spec.2.symm hτ.symm
              refine Finset.mem_filter.mpr ⟨?_, by simp⟩
              rw [hpair, Equiv.apply_symm_apply]
              exact hex.choose_spec.1
            · intro v₁ _ v₂ _ hEq
              exact congrArg Prod.fst ((combinedIndexEquiv V T).injective hEq)
            · intro c hc
              rcases Finset.mem_filter.mp hc with ⟨hcMem, hcType⟩
              refine ⟨((combinedIndexEquiv V T).symm c).1, ?_, ?_⟩
              · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have hex : ∃ c' ∈ cfg.configs,
                    ((combinedIndexEquiv V T).symm c').1 = ((combinedIndexEquiv V T).symm c).1 :=
                  ⟨c, hcMem, rfl⟩
                simp only [g, hex, ↓reduceDIte]
                have hchoose : hex.choose = c :=
                  cfg.distinct_voxels hex.choose_spec.1 hcMem hex.choose_spec.2
                rw [hchoose, hcType]
              · have hpair : (((combinedIndexEquiv V T).symm c).1, τ) =
                    (combinedIndexEquiv V T).symm c := Prod.ext rfl hcType.symm
                rw [hpair, Equiv.apply_symm_apply]
        ⟨g, hfib⟩
      invFun := fun ⟨g, hg⟩ ↦
        let occ : Finset (Fin (V ^ 3)) := Finset.univ.filter fun v ↦ g v ≠ Fin.last T
        let toType : ∀ v : occ, Fin T := fun v ↦
          have hj : g v.1 ≠ Fin.last T := (Finset.mem_filter.mp v.2).2
          ⟨(g v.1).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (g v.1).isLt)
            (fun h ↦ hj (Fin.ext h))⟩
        let cfgs : Finset (Fin (V ^ 3 * T)) :=
          occ.attach.image fun v ↦ combinedIndexEquiv V T (v.1, toType v)
        have hinj : Function.Injective fun v : occ ↦ combinedIndexEquiv V T (v.1, toType v) := by
          intro v₁ v₂ h
          exact Subtype.ext (congrArg Prod.fst ((combinedIndexEquiv V T).injective h))
        have hocc_compl : (Finset.univ \ occ).card = V ^ 3 - A := by
          have heq : Finset.univ \ occ =
              Finset.univ.filter fun v : Fin (V ^ 3) ↦ g v = Fin.last T := by
            ext v; simp [occ]
          rw [heq]
          simpa using hg (Fin.last T)
        have hocc_card : occ.card = A := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ occ)
          rw [hocc_compl, Finset.card_univ, Fintype.card_fin] at h1
          omega
        have hcard : cfgs.card = A := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hocc_card]
        have hdis : Set.InjOn (fun c ↦ ((combinedIndexEquiv V T).symm c).1)
            (cfgs : Set (Fin (V ^ 3 * T))) := by
          intro c₁ hc₁ c₂ hc₂ hEq
          rcases Finset.mem_image.mp hc₁ with ⟨v₁, _, rfl⟩
          rcases Finset.mem_image.mp hc₂ with ⟨v₂, _, rfl⟩
          simp only [Equiv.symm_apply_apply] at hEq
          rw [Subtype.ext hEq]
        have hcnt : ∀ τ : Fin T,
            (cfgs.filter fun c ↦ ((combinedIndexEquiv V T).symm c).2 = τ).card = m τ := by
          intro τ
          have hbi : (cfgs.filter fun c ↦ ((combinedIndexEquiv V T).symm c).2 = τ).card =
              (Finset.univ.filter fun v : Fin (V ^ 3) ↦ g v = τ.castSucc).card := by
            refine Finset.card_bij (fun c _ ↦ ((combinedIndexEquiv V T).symm c).1) ?_ ?_ ?_
            · intro c hc
              rcases Finset.mem_filter.mp hc with ⟨hcMem, hcType⟩
              rcases Finset.mem_image.mp hcMem with ⟨w, _, rfl⟩
              simp only [Equiv.symm_apply_apply] at hcType ⊢
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hval : (g w.1).val = τ.val := congrArg Fin.val hcType
              exact Fin.ext hval
            · intro c₁ hc₁ c₂ hc₂ hEq
              have h1 := (Finset.mem_filter.mp hc₁).2
              have h2 := (Finset.mem_filter.mp hc₂).2
              apply (combinedIndexEquiv V T).symm.injective
              exact Prod.ext hEq (h1.trans h2.symm)
            · intro v hv
              have hgv : g v = τ.castSucc := (Finset.mem_filter.mp hv).2
              have hvOcc : v ∈ occ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgv ▸ (Fin.castSucc_lt_last τ).ne⟩
              have htv : toType ⟨v, hvOcc⟩ = τ := Fin.ext (by simp [toType, hgv])
              refine ⟨combinedIndexEquiv V T (v, τ), ?_, by simp⟩
              refine Finset.mem_filter.mpr ⟨?_, by simp⟩
              exact Finset.mem_image.mpr ⟨⟨v, hvOcc⟩, Finset.mem_attach _ _, by rw [htv]⟩
          rw [hbi]
          simpa using hg τ.castSucc
        ⟨⟨cfgs, hcard, hdis⟩, hcnt⟩
      left_inv := fun cfg ↦ by
        apply FixedCompVoxelConfig.ext
        ext c
        dsimp only
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_filter, Finset.mem_univ]
        constructor
        · rintro ⟨v, hv, rfl⟩
          have hex : ∃ c' ∈ cfg.configs, ((combinedIndexEquiv V T).symm c').1 = v := by
            by_contra hnot
            simp only [hnot, ↓reduceDIte] at hv
            exact hv rfl
          have htau : (⟨(if hv' : ∃ c' ∈ cfg.configs, ((combinedIndexEquiv V T).symm c').1 = v then
                ((combinedIndexEquiv V T).symm hv'.choose).2.castSucc
              else Fin.last T).val,
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Fin.isLt _))
                (fun h ↦ hv (Fin.ext h))⟩ : Fin T) =
              ((combinedIndexEquiv V T).symm hex.choose).2 := by
            apply Fin.ext
            simp [hex]
          rw [htau]
          have hpair : (v, ((combinedIndexEquiv V T).symm hex.choose).2) =
              (combinedIndexEquiv V T).symm hex.choose :=
            Prod.ext hex.choose_spec.2.symm rfl
          rw [hpair, Equiv.apply_symm_apply]
          exact hex.choose_spec.1
        · intro hc
          have hex : ∃ c' ∈ cfg.configs,
              ((combinedIndexEquiv V T).symm c').1 = ((combinedIndexEquiv V T).symm c).1 :=
            ⟨c, hc, rfl⟩
          have hv : (if hv' : ∃ c' ∈ cfg.configs,
                ((combinedIndexEquiv V T).symm c').1 = ((combinedIndexEquiv V T).symm c).1 then
              ((combinedIndexEquiv V T).symm hv'.choose).2.castSucc
            else Fin.last T) ≠ Fin.last T := by
            simp [hex, (Fin.castSucc_lt_last _).ne]
          refine ⟨((combinedIndexEquiv V T).symm c).1, hv, ?_⟩
          have hchoose : hex.choose = c :=
            cfg.distinct_voxels hex.choose_spec.1 hc hex.choose_spec.2
          have htau : (⟨(if hv' : ∃ c' ∈ cfg.configs,
                ((combinedIndexEquiv V T).symm c').1 = ((combinedIndexEquiv V T).symm c).1 then
              ((combinedIndexEquiv V T).symm hv'.choose).2.castSucc
            else Fin.last T).val,
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Fin.isLt _))
                (fun h ↦ hv (Fin.ext h))⟩ : Fin T) = ((combinedIndexEquiv V T).symm c).2 := by
            apply Fin.ext
            simp [hex, hchoose]
          rw [htau]
          exact (combinedIndexEquiv V T).apply_symm_apply c
      right_inv := fun ⟨g, hg⟩ ↦ by
        apply Subtype.ext
        funext v
        dsimp only
        let occ : Finset (Fin (V ^ 3)) := Finset.univ.filter fun w ↦ g w ≠ Fin.last T
        let toType : ∀ w : occ, Fin T := fun w ↦
          have hj : g w.1 ≠ Fin.last T := (Finset.mem_filter.mp w.2).2
          ⟨(g w.1).val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (g w.1).isLt)
            (fun h ↦ hj (Fin.ext h))⟩
        let cfgs : Finset (Fin (V ^ 3 * T)) :=
          occ.attach.image fun w ↦ combinedIndexEquiv V T (w.1, toType w)
        by_cases hlast : g v = Fin.last T
        · have hnot : ¬ ∃ c ∈ cfgs, ((combinedIndexEquiv V T).symm c).1 = v := by
            rintro ⟨c, hc, hcv⟩
            rcases Finset.mem_image.mp hc with ⟨w, _, rfl⟩
            simp only [Equiv.symm_apply_apply] at hcv
            have hwne : g w.1 ≠ Fin.last T := (Finset.mem_filter.mp w.2).2
            exact hwne (hcv ▸ hlast)
          change (if hv : ∃ c ∈ cfgs, ((combinedIndexEquiv V T).symm c).1 = v then
            ((combinedIndexEquiv V T).symm hv.choose).2.castSucc else Fin.last T) = g v
          simp only [hnot, ↓reduceDIte, hlast]
        · have hvOcc : v ∈ occ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
          have hex : ∃ c ∈ cfgs, ((combinedIndexEquiv V T).symm c).1 = v := by
            refine ⟨combinedIndexEquiv V T (v, toType ⟨v, hvOcc⟩), ?_, by simp⟩
            exact Finset.mem_image.mpr ⟨⟨v, hvOcc⟩, Finset.mem_attach _ _, rfl⟩
          change (if hv : ∃ c ∈ cfgs, ((combinedIndexEquiv V T).symm c).1 = v then
            ((combinedIndexEquiv V T).symm hv.choose).2.castSucc else Fin.last T) = g v
          simp only [hex, ↓reduceDIte]
          rcases Finset.mem_image.mp hex.choose_spec.1 with ⟨w, _, hw⟩
          have hwv : w.1 = v := by
            have h1 := hex.choose_spec.2
            rw [← hw, Equiv.symm_apply_apply] at h1
            exact h1
          apply Fin.ext
          rw [← hw, Equiv.symm_apply_apply, Fin.val_castSucc]
          exact congrArg (fun x ↦ (g x).val) hwv }

/-- Exact cardinality of fixed-composition collision-free configurations
(`main.tex`, Appendix A, Eq. (15) `\label{eq:hatCpp}`):
`|\hat{\mathcal{C}}''| = \hat{C}'' = \binom{V³}{m_1, ..., m_T, V³ - A}`. -/
theorem card_fixedCompVoxelConfig {V T A : ℕ} {m : Fin T → ℕ}
    (hm : ∑ τ : Fin T, m τ = A) (hA : A ≤ V ^ 3) :
    Fintype.card (FixedCompVoxelConfig V T A m) = fixedCompConfigCount V T A m := by
  classical
  rw [Fintype.card_congr (fixedCompLabelEquiv V T A m hA)]
  have hsum : ∑ j : Fin (T + 1), Fin.snoc (α := fun _ ↦ ℕ) m (V ^ 3 - A) j =
      Fintype.card (Fin (V ^ 3)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hm, Fintype.card_fin]
    omega
  unfold fixedCompConfigCount
  convert card_fiber_maps_fintype (Fin.snoc (α := fun _ ↦ ℕ) m (V ^ 3 - A)) hsum

/-- Fixing the chemical composition never increases the number of feasible configurations
(`main.tex`, Appendix A): `\hat{C}'' ≤ \hat{C}'`. -/
theorem fixedCompConfigCount_le_unorderedConfigCount {V T A : ℕ} {m : Fin T → ℕ}
    (hm : ∑ τ : Fin T, m τ = A) (hA : A ≤ V ^ 3) :
    fixedCompConfigCount V T A m ≤ unorderedConfigCount V T A := by
  rw [← card_fixedCompVoxelConfig hm hA, ← card_unorderedVoxelConfig]
  refine Fintype.card_le_of_injective FixedCompVoxelConfig.toUnorderedVoxelConfig ?_
  intro x y h
  exact FixedCompVoxelConfig.ext (congrArg UnorderedVoxelConfig.configs h)

/-- Multinomial identity: summing `\hat{C}''` over all compositions `m : Fin T → ℕ` with
`∑ τ, m τ = A` recovers `\hat{C}' = \binom{V³}{A} T^A`. -/
theorem sum_fixedCompConfigCount_eq_unordered {V T A : ℕ} (hA : A ≤ V ^ 3) :
    ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin T)) A,
        fixedCompConfigCount V T A m =
      unorderedConfigCount V T A := by
  classical
  have hterm : ∀ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin T)) A,
      fixedCompConfigCount V T A m = (V ^ 3).choose A * Nat.multinomial Finset.univ m := by
    intro m hm
    have hsum : ∑ τ : Fin T, m τ = A := (Finset.mem_piAntidiag.mp hm).1
    unfold fixedCompConfigCount
    let f : Fin (T + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) m (V ^ 3 - A)
    have hspec1 := Nat.multinomial_spec (s := (Finset.univ : Finset (Fin (T + 1)))) (f := f)
    have hspec2 := Nat.multinomial_spec (s := (Finset.univ : Finset (Fin T))) (f := m)
    have hsum1 : ∑ j : Fin (T + 1), f j = V ^ 3 := by
      rw [Fin.sum_univ_castSucc]
      simp only [f, Fin.snoc_castSucc, Fin.snoc_last, hsum]
      omega
    have hprod1 : ∏ j : Fin (T + 1), Nat.factorial (f j) =
        (∏ τ : Fin T, Nat.factorial (m τ)) * Nat.factorial (V ^ 3 - A) := by
      rw [Fin.prod_univ_castSucc]
      simp [f]
    rw [hsum1, hprod1] at hspec1
    rw [hsum] at hspec2
    have hchoose : (V ^ 3).choose A * A.factorial * (V ^ 3 - A).factorial = (V ^ 3).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial hA
      linarith
    have hmul : (∏ τ : Fin T, Nat.factorial (m τ)) * (V ^ 3 - A).factorial *
        Nat.multinomial Finset.univ f =
        (∏ τ : Fin T, Nat.factorial (m τ)) * (V ^ 3 - A).factorial *
        ((V ^ 3).choose A * Nat.multinomial Finset.univ m) := by
      rw [hspec1, ← hchoose]
      calc
        (V ^ 3).choose A * A.factorial * (V ^ 3 - A).factorial
          = (V ^ 3).choose A *
              ((∏ τ : Fin T, Nat.factorial (m τ)) * Nat.multinomial Finset.univ m) *
              (V ^ 3 - A).factorial := by rw [← hspec2]
        _ = (∏ τ : Fin T, Nat.factorial (m τ)) * (V ^ 3 - A).factorial *
              ((V ^ 3).choose A * Nat.multinomial Finset.univ m) := by ring
    have hpos : 0 < (∏ τ : Fin T, Nat.factorial (m τ)) * (V ^ 3 - A).factorial :=
      Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _) (Nat.factorial_pos _)
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hmultinom : ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin T)) A,
      Nat.multinomial Finset.univ m = T ^ A := by
    have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin T))
      (fun _ : Fin T ↦ (1 : ℕ)) A
    simpa [Finset.sum_const, Finset.prod_const] using h.symm
  rw [hmultinom]
  rfl

end Papers.arxiv_2607_26925

end
