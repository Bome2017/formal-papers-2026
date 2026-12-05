module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyu Hu, "Lonely Runners over Function
   Fields: Quantized Phase--Riesz product", arXiv:2608.18818, https://arxiv.org/abs/2608.18818.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18818.Covering
public import Papers.arxiv_2608_18818.Variational
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Codimension-Four Kernel Sunflowers for $k = 2$

This module establishes the finite-field partial-circulant sunflower machinery for $k = 2$
covering families under standard Lean axioms, proving automatic $D \ge 3$ and $r \ge 1$ bounds
whenever a covering family has maximum codimension-four sunflower size $r \le q$.

## Main declarations

* `Papers.arxiv_2608_18818.IsCodimFourSunflower`,
  `Papers.arxiv_2608_18818.maxCodimFourSunflower`: codimension-four sunflowers in the
  set of partial-circulant kernels `kernelSet F D cF`.
* `Papers.arxiv_2608_18818.three_le_of_covering_of_maxCodimFourSunflower_le`: automatic
  lower bound $3 \le D$ and $1 \le r$ whenever a $k = 2$ covering family has maximum
  codimension-four sunflower size $r \le q$.
* `Papers.arxiv_2608_18818.initialCoveringBound`: the initial-phase covering contribution
  bound $S_{\mathrm{init}}(q, D, r)$.
* Submodule cardinality, finite-field, and degree-$2$ covering helpers `card_field_pos_real`,
  `one_lt_card_field_real`, `two_le_card_field`, `natCard_submodule_real`,
  `card_private_vectors_v4_ge`, `monicFamily_eq_standardMonicFamily_of_deg_two`, and
  `two_le_deg_of_covering_two` shared with `Papers.arxiv_2608_18818.SecondCase.Ordering`,
  `Papers.arxiv_2608_18818.SecondCase.LargeSunflowers`, and
  `Papers.arxiv_2608_18818.SecondCase`.

## Source correspondence

In `Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex`:

* Section 6.2: `IsCodimFourSunflower`, `maxCodimFourSunflower`,
  `three_le_of_covering_of_maxCodimFourSunflower_le`, `initialCoveringBound`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2608_18818

/-! ### Shared finite-field and subspace dimension helpers -/

section Helpers

lemma card_field_pos_real (F : Type*) [Field F] [Fintype F] : (0 : ℝ) < (Fintype.card F : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma one_lt_card_field_real (F : Type*) [Field F] [Fintype F] :
    (1 : ℝ) < (Fintype.card F : ℝ) :=
  Nat.one_lt_cast.mpr Fintype.one_lt_card

lemma two_le_card_field (F : Type*) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

lemma natCard_submodule {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [Finite W] (U : Submodule F W) :
    Nat.card U = Fintype.card F ^ Module.finrank F U := by
  let _ : Fintype U := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := U)]

lemma natCard_submodule_real {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [Finite W] (U : Submodule F W) :
    (Nat.card U : ℝ) = (Fintype.card F : ℝ) ^ (Module.finrank F U : ℤ) := by
  rw [natCard_submodule, Nat.cast_pow, zpow_natCast]

lemma ncard_submodule_eq_pow {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [Finite W] (U : Submodule F W) :
    ((U : Set W).ncard : ℝ) = (Fintype.card F : ℝ) ^ (Module.finrank F U : ℤ) := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_submodule_real U

lemma finrank_eq_of_natCard_eq_zpow {F W : Type*} [Field F] [Fintype F] [AddCommGroup W]
    [Module F W] [Finite W] {U : Submodule F W} {m : ℤ}
    (h : (Nat.card U : ℝ) = (Fintype.card F : ℝ) ^ m) :
    (Module.finrank F U : ℤ) = m := by
  rw [natCard_submodule_real] at h
  exact (StrictMono.injective (zpow_right_strictMono₀ (one_lt_card_field_real F))) h

lemma finrank_inf_ge_of_codim_two {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {D : ℕ} (K₁ K₂ : Submodule F W)
    (h1 : Module.finrank F K₁ = D) (h2 : Module.finrank F K₂ = D)
    (hW : Module.finrank F W = D + 2) :
    D - 2 ≤ Module.finrank F ↥(K₁ ⊓ K₂) := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq K₁ K₂
  change Module.finrank F ↥(K₁ ⊔ K₂) + Module.finrank F ↥(K₁ ⊓ K₂) =
    Module.finrank F ↥K₁ + Module.finrank F ↥K₂ at hgrass
  have hsup : Module.finrank F ↥(K₁ ⊔ K₂) ≤ D + 2 :=
    (Submodule.finrank_le (K₁ ⊔ K₂)).trans_eq hW
  omega

end Helpers

/-! ### Kernel normalization and codimension-four sunflowers -/

section KernelSunflowers

/-- Set of distinct $k = 2$ partial-circulant kernels `{circulantKernel F D 2 f | f ∈ cF}`. -/
noncomputable def kernelSet (F : Type*) [Field F] (D : ℕ) (cF : Finset F[X]) :
    Finset (Submodule F (Polynomial.degreeLT F (D + 2))) := by
  classical
  exact cF.image (circulantKernel F D 2)

theorem kernelSet_def (F : Type*) [Field F] (D : ℕ) (cF : Finset F[X]) :
    kernelSet F D cF = by
      classical
      exact cF.image (circulantKernel F D 2) := by
  rfl

@[simp, grind =]
theorem mem_kernelSet_iff {F : Type*} [Field F] {D : ℕ} {cF : Finset F[X]}
    {K : Submodule F (Polynomial.degreeLT F (D + 2))} :
    K ∈ kernelSet F D cF ↔ ∃ f ∈ cF, circulantKernel F D 2 f = K := by
  classical
  rw [kernelSet_def, Finset.mem_image]

theorem card_kernelSet_le {F : Type*} [Field F] (D : ℕ) (cF : Finset F[X]) :
    (kernelSet F D cF).card ≤ cF.card := by
  classical
  rw [kernelSet_def]
  exact Finset.card_image_le

private lemma circulantBlock_C_mul {F : Type*} [Field F] {D k : ℕ} {c : F} (hc : c ≠ 0)
    (f : F[X]) : circulantBlock F D k (Polynomial.C c * f) = circulantBlock F D k f := by
  ext g
  simp only [mem_circulantBlock_iff]
  refine ⟨fun ⟨a, ha, hg⟩ ↦ ⟨Polynomial.C c * a, ?_, by rw [hg]; ring⟩,
    fun ⟨a, ha, hg⟩ ↦ ⟨Polynomial.C c⁻¹ * a, ?_, ?_⟩⟩
  · rw [← Polynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ c ha
  · rw [← Polynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ c⁻¹ ha
  · rw [hg]; calc
      f * a = (Polynomial.C c * Polynomial.C c⁻¹) * (f * a) := by
          rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, one_mul]
      _ = Polynomial.C c * f * (Polynomial.C c⁻¹ * a) := by ring

private lemma circulantKernel_toMonic {F : Type*} [Field F] {D k : ℕ} {f : F[X]} (hf : f ≠ 0) :
    circulantKernel F D k (toMonic f) = circulantKernel F D k f := by
  rw [circulantKernel_def, circulantKernel_def, toMonic_def,
    circulantBlock_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf))]

theorem kernelSet_monicFamily {F : Type*} [Field F] (D : ℕ) {cF : Finset F[X]}
    (hne : ∀ f ∈ cF, f ≠ 0) : kernelSet F D (monicFamily F cF) = kernelSet F D cF := by
  ext K
  simp only [mem_kernelSet_iff, mem_monicFamily_iff]
  refine ⟨fun ⟨g, ⟨f, hf, hfg⟩, hK⟩ ↦ ⟨f, hf, ?_⟩,
    fun ⟨f, hf, hK⟩ ↦ ⟨toMonic f, ⟨f, hf, rfl⟩, by rwa [circulantKernel_toMonic (hne f hf)]⟩⟩
  rw [← hfg, circulantKernel_toMonic (hne f hf)] at hK
  exact hK

lemma circulantKernel_injOn_monic {F : Type*} [Field F] {D k : ℕ} (hk : 1 ≤ k)
    {f₁ f₂ : F[X]} (hm₁ : f₁.Monic) (hd₁ : f₁.natDegree ≤ D) (hm₂ : f₂.Monic)
    (hd₂ : f₂.natDegree ≤ D) (heq : circulantKernel F D k f₁ = circulantKernel F D k f₂) :
    f₁ = f₂ := by
  have hblk : circulantBlock F D k f₁ = circulantBlock F D k f₂ := by
    rw [← perpSubspace_circulantKernel F D k f₁, heq, perpSubspace_circulantKernel]
  have h1_mem : (1 : F[X]) ∈ Polynomial.degreeLT F k :=
    Polynomial.mem_degreeLT.mpr (Polynomial.degree_one_le.trans_lt (WithBot.coe_pos.mpr hk))
  have hf₁_deg : f₁ ∈ Polynomial.degreeLT F (D + k) := by
    simpa only [mul_one] using mul_mem_degreeLT_of_natDegree_le F hd₁ h1_mem
  have hf₂_deg : f₂ ∈ Polynomial.degreeLT F (D + k) := by
    simpa only [mul_one] using mul_mem_degreeLT_of_natDegree_le F hd₂ h1_mem
  have hf₁_mem : (⟨f₁, hf₁_deg⟩ : Polynomial.degreeLT F (D + k)) ∈ circulantBlock F D k f₂ := by
    rw [← hblk]
    exact (mem_circulantBlock_iff F).mpr ⟨1, h1_mem, (mul_one f₁).symm⟩
  have hf₂_mem : (⟨f₂, hf₂_deg⟩ : Polynomial.degreeLT F (D + k)) ∈ circulantBlock F D k f₁ := by
    rw [hblk]
    exact (mem_circulantBlock_iff F).mpr ⟨1, h1_mem, (mul_one f₂).symm⟩
  obtain ⟨a, -, ha⟩ := (mem_circulantBlock_iff F).mp hf₁_mem
  obtain ⟨b, -, hb⟩ := (mem_circulantBlock_iff F).mp hf₂_mem
  exact Polynomial.eq_of_monic_of_associated hm₁ hm₂
    (associated_of_dvd_dvd ⟨b, hb⟩ ⟨a, ha⟩)

lemma card_kernelSet_eq_card_of_monic {F : Type*} [Field F] {D : ℕ} {cFm : Finset F[X]}
    (hmon : ∀ f ∈ cFm, f.Monic) (hdeg : ∀ f ∈ cFm, f.natDegree ≤ D) :
    (kernelSet F D cFm).card = cFm.card := by
  classical
  rw [kernelSet_def]
  exact Finset.card_image_iff.mpr fun f₁ hf₁ f₂ hf₂ heq ↦
    circulantKernel_injOn_monic (by omega) (hmon f₁ hf₁) (hdeg f₁ hf₁)
      (hmon f₂ hf₂) (hdeg f₂ hf₂) heq

/-- A finite set $S$ of subspaces of $V_{D+2}$ is a *codimension-four sunflower* if there exists a
common core subspace $C \le V_{D+2}$ of cardinality $q^{D - 2}$ (codimension four in $V_{D+2}$)
such that every pair of distinct subspaces in $S$ meets in $C$. -/
def IsCodimFourSunflower (F : Type*) [Field F] [Fintype F] (D : ℕ)
    (S : Finset (Submodule F (Polynomial.degreeLT F (D + 2)))) : Prop :=
  ∃ C : Submodule F (Polynomial.degreeLT F (D + 2)),
    (Nat.card C : ℝ) = (Fintype.card F : ℝ) ^ ((D : ℤ) - 2) ∧
    ∀ K₁ ∈ S, ∀ K₂ ∈ S, K₁ ≠ K₂ → K₁ ⊓ K₂ = C

theorem isCodimFourSunflower_def (F : Type*) [Field F] [Fintype F] (D : ℕ)
    (S : Finset (Submodule F (Polynomial.degreeLT F (D + 2)))) :
    IsCodimFourSunflower F D S =
      (∃ C : Submodule F (Polynomial.degreeLT F (D + 2)),
        (Nat.card C : ℝ) = (Fintype.card F : ℝ) ^ ((D : ℤ) - 2) ∧
        ∀ K₁ ∈ S, ∀ K₂ ∈ S, K₁ ≠ K₂ → K₁ ⊓ K₂ = C) := by
  rfl

@[simp, grind =]
theorem isCodimFourSunflower_iff {F : Type*} [Field F] [Fintype F] {D : ℕ}
    {S : Finset (Submodule F (Polynomial.degreeLT F (D + 2)))} :
    IsCodimFourSunflower F D S ↔
      ∃ C : Submodule F (Polynomial.degreeLT F (D + 2)),
        (Nat.card C : ℝ) = (Fintype.card F : ℝ) ^ ((D : ℤ) - 2) ∧
        ∀ K₁ ∈ S, ∀ K₂ ∈ S, K₁ ≠ K₂ → K₁ ⊓ K₂ = C :=
  Iff.rfl

/-- Maximum cardinality of a codimension-four sunflower contained in `kernelSet F D cF`. -/
noncomputable def maxCodimFourSunflower (F : Type*) [Field F] [Fintype F] (D : ℕ)
    (cF : Finset F[X]) : ℕ := by
  classical
  exact ((kernelSet F D cF).powerset.filter (IsCodimFourSunflower F D)).sup Finset.card

theorem maxCodimFourSunflower_def (F : Type*) [Field F] [Fintype F] (D : ℕ) (cF : Finset F[X]) :
    maxCodimFourSunflower F D cF = by
      classical
      exact ((kernelSet F D cF).powerset.filter (IsCodimFourSunflower F D)).sup Finset.card := by
  rfl

theorem card_le_maxCodimFourSunflower {F : Type*} [Field F] [Fintype F] {D : ℕ}
    {cF : Finset F[X]} {S : Finset (Submodule F (Polynomial.degreeLT F (D + 2)))}
    (hsub : S ⊆ kernelSet F D cF) (hsun : IsCodimFourSunflower F D S) :
    S.card ≤ maxCodimFourSunflower F D cF := by
  classical
  rw [maxCodimFourSunflower_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hsun⟩)

theorem maxCodimFourSunflower_le_card_kernelSet {F : Type*} [Field F] [Fintype F] (D : ℕ)
    (cF : Finset F[X]) : maxCodimFourSunflower F D cF ≤ (kernelSet F D cF).card := by
  classical
  rw [maxCodimFourSunflower_def]
  refine Finset.sup_le fun S hS ↦ ?_
  exact Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)

theorem maxCodimFourSunflower_monicFamily {F : Type*} [Field F] [Fintype F] (D : ℕ)
    {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) :
    maxCodimFourSunflower F D (monicFamily F cF) = maxCodimFourSunflower F D cF := by
  classical
  simp only [maxCodimFourSunflower_def, kernelSet_monicFamily D hne]

lemma exists_codimFourSunflower_eq_max {F : Type*} [Field F] [Fintype F] {D : ℕ}
    {cF : Finset F[X]} (hpos : 1 ≤ maxCodimFourSunflower F D cF) :
    ∃ S ⊆ kernelSet F D cF, IsCodimFourSunflower F D S ∧
      S.card = maxCodimFourSunflower F D cF := by
  classical
  let fam := ((kernelSet F D cF).powerset.filter (IsCodimFourSunflower F D))
  have hne : fam.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : maxCodimFourSunflower F D cF = 0 := by
      rw [maxCodimFourSunflower_def]; change fam.sup Finset.card = 0; rw [hemp]; rfl
    omega
  obtain ⟨S, hS, hsup⟩ := Finset.exists_mem_eq_sup fam hne Finset.card
  rw [maxCodimFourSunflower_def]
  exact ⟨S, Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1,
    (Finset.mem_filter.mp hS).2, hsup.symm⟩

private lemma exists_subspace_of_finrank_le {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (U : Submodule F W) {m : ℕ} (hm : m ≤ Module.finrank F U) :
    ∃ C : Submodule F W, C ≤ U ∧ Module.finrank F C = m := by
  classical
  let b := Module.finBasis F U
  let emb : Fin m ↪ Fin (Module.finrank F U) :=
    { toFun := fun j ↦ ⟨j.1, j.2.trans_le hm⟩
      inj' := fun a b h ↦ Fin.ext (by
        have hv := congrArg Fin.val h
        simpa using hv) }
  let f : Fin m → U := b ∘ emb
  have hli : LinearIndependent F f := b.linearIndependent.comp emb emb.injective
  let C₀ : Submodule F U := Submodule.span F (Set.range f)
  have hfin : Module.finrank F C₀ = m := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨C₀.map U.subtype, Submodule.map_subtype_le U C₀, ?_⟩
  rw [Submodule.finrank_map_subtype_eq, hfin]

/-- Initial-phase covering upper bound
$S_{\mathrm{init}} = q^D + (r - 1)(q^D - q^{D - 2}) + (r - 1)^2(q^D - r q^{D - 2} +
(r - 1) q^{D - 3})$ for the first $1 + r(r - 1)$ partial-circulant kernels. -/
noncomputable def initialCoveringBound (q D r : ℕ) : ℝ :=
  (q : ℝ) ^ D + ((r : ℝ) - 1) * ((q : ℝ) ^ D - (q : ℝ) ^ ((D : ℤ) - 2)) +
    ((r : ℝ) - 1) ^ 2 *
      ((q : ℝ) ^ D - (r : ℝ) * (q : ℝ) ^ ((D : ℤ) - 2) +
        ((r : ℝ) - 1) * (q : ℝ) ^ ((D : ℤ) - 3))

theorem initialCoveringBound_def (q D r : ℕ) :
    initialCoveringBound q D r =
      (q : ℝ) ^ D + ((r : ℝ) - 1) * ((q : ℝ) ^ D - (q : ℝ) ^ ((D : ℤ) - 2)) +
        ((r : ℝ) - 1) ^ 2 *
          ((q : ℝ) ^ D - (r : ℝ) * (q : ℝ) ^ ((D : ℤ) - 2) +
            ((r : ℝ) - 1) * (q : ℝ) ^ ((D : ℤ) - 3)) := by
  rfl

/-- Every monic polynomial $h \in \mathrm{standardMonicFamily}\,F\,2$ owns at least $(q - 1)^2$
private vectors in $V_4 = F[X]_{<4}$ belonging to no other kernel $K_{h'}$ ($h' \ne h$). -/
lemma card_private_vectors_v4_ge {F : Type*} [Field F] [Fintype F] {h : F[X]}
    (hh : h ∈ standardMonicFamily F 2) :
    (Fintype.card F - 1) ^ 2 ≤
      ((circulantKernel F 2 2 h : Set (Polynomial.degreeLT F 4)) \
        ⋃ h' ∈ (standardMonicFamily F 2 : Set F[X]) \ {h},
          (circulantKernel F 2 2 h' : Set (Polynomial.degreeLT F 4))).ncard := by
  classical
  obtain ⟨hh_mon, hh_deg⟩ := mem_standardMonicFamily_iff.mp hh
  let q := Fintype.card F
  have hq2 : 2 ≤ q := two_le_card_field F
  let Kh : Finset (Polynomial.degreeLT F 4) :=
    (circulantKernel F 2 2 h : Set (Polynomial.degreeLT F 4)).toFinset
  let Sh : Finset (Polynomial.degreeLT F 4) :=
    Kh.filter fun x ↦ ∃ h' ∈ (standardMonicFamily F 2).erase h, x ∈ circulantKernel F 2 2 h'
  have hpriv_eq :
      ((circulantKernel F 2 2 h : Set (Polynomial.degreeLT F 4)) \
        ⋃ h' ∈ (standardMonicFamily F 2 : Set F[X]) \ {h},
          (circulantKernel F 2 2 h' : Set (Polynomial.degreeLT F 4))).ncard =
      (Kh \ Sh).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext x
    simp only [Set.mem_toFinset, Set.mem_sdiff, SetLike.mem_coe, Set.mem_iUnion,
      Set.mem_singleton_iff, Finset.mem_erase, Finset.mem_sdiff, Kh, Sh, Finset.mem_filter]
    exact ⟨fun ⟨hx, hno⟩ ↦ ⟨hx, fun ⟨_, h', ⟨hne, hh'⟩, hxk⟩ ↦ hno ⟨h', ⟨hh', hne⟩, hxk⟩⟩,
      fun ⟨hx, hno⟩ ↦ ⟨hx, fun ⟨h', ⟨hh', hne⟩, hxk⟩ ↦ hno ⟨hx, h', ⟨hne, hh'⟩, hxk⟩⟩⟩
  rw [hpriv_eq]
  have hKh_card : Kh.card = q ^ 2 := by
    rw [← Set.ncard_eq_toFinset_card' (circulantKernel F 2 2 h : Set (Polynomial.degreeLT F 4)),
      ← Nat.card_coe_set_eq]
    change Nat.card (circulantKernel F 2 2 h) = q ^ 2
    rw [Nat.card_eq_fintype_card]
    exact card_circulantKernel F hh_mon.ne_zero hh_deg
  have hminors : ∀ x ∈ Sh,
      x.1.coeff 0 * x.1.coeff 2 = x.1.coeff 1 ^ 2 ∧
      x.1.coeff 0 * x.1.coeff 3 = x.1.coeff 1 * x.1.coeff 2 ∧
      x.1.coeff 1 * x.1.coeff 3 = x.1.coeff 2 ^ 2 := by
    intro x hx
    obtain ⟨hxK, h', hh'mem, hxK'⟩ := Finset.mem_filter.mp hx
    have hh'ne : h' ≠ h := (Finset.mem_erase.mp hh'mem).1
    obtain ⟨hh'_mon, hh'_deg⟩ := mem_standardMonicFamily_iff.mp (Finset.mem_erase.mp hh'mem).2
    have hx_eq := (mem_circulantKernel_iff F hh_deg).mp (Set.mem_toFinset.mp hxK)
    have hx'_eq := (mem_circulantKernel_iff F hh'_deg).mp hxK'
    have e1 : h.coeff 0 * x.1.coeff 0 + h.coeff 1 * x.1.coeff 1 + h.coeff 2 * x.1.coeff 2 = 0 := by
      simpa [Finset.sum_range_succ, add_assoc] using hx_eq 0
    have e2 : h.coeff 0 * x.1.coeff 1 + h.coeff 1 * x.1.coeff 2 + h.coeff 2 * x.1.coeff 3 = 0 := by
      simpa [Finset.sum_range_succ, add_assoc] using hx_eq 1
    have e3 :
        h'.coeff 0 * x.1.coeff 0 + h'.coeff 1 * x.1.coeff 1 + h'.coeff 2 * x.1.coeff 2 = 0 := by
      simpa [Finset.sum_range_succ, add_assoc] using hx'_eq 0
    have e4 :
        h'.coeff 0 * x.1.coeff 1 + h'.coeff 1 * x.1.coeff 2 + h'.coeff 2 * x.1.coeff 3 = 0 := by
      simpa [Finset.sum_range_succ, add_assoc] using hx'_eq 1
    set m₀₁ : F := h.coeff 0 * h'.coeff 1 - h.coeff 1 * h'.coeff 0
    set m₀₂ : F := h.coeff 0 * h'.coeff 2 - h.coeff 2 * h'.coeff 0
    set m₁₂ : F := h.coeff 1 * h'.coeff 2 - h.coeff 2 * h'.coeff 1
    have hm_not_all : ¬ (m₀₁ = 0 ∧ m₀₂ = 0 ∧ m₁₂ = 0) := by
      rintro ⟨h01, h02, h12⟩
      apply hh'ne
      have hd_eq : h'.natDegree = h.natDegree := by
        by_contra hne_d
        rcases lt_or_gt_of_ne hne_d with hlt | hgt
        · have hc0 : h'.coeff h.natDegree = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
          have hc1 : h.coeff h.natDegree = 1 := hh_mon.coeff_natDegree
          have hc'1 : h'.coeff h'.natDegree = 1 := hh'_mon.coeff_natDegree
          have hd2 : h.natDegree ≤ 2 := hh_deg
          interval_cases h.natDegree <;> interval_cases h'.natDegree <;>
            simp_all only [m₀₁, m₀₂, m₁₂] <;> norm_num at *
        · have hc0 : h.coeff h'.natDegree = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
          have hc1 : h.coeff h.natDegree = 1 := hh_mon.coeff_natDegree
          have hc'1 : h'.coeff h'.natDegree = 1 := hh'_mon.coeff_natDegree
          have hd'2 : h'.natDegree ≤ 2 := hh'_deg
          interval_cases h'.natDegree <;> interval_cases h.natDegree <;>
            simp_all only [m₀₁, m₀₂, m₁₂] <;> norm_num at *
      have hc0_eq : h'.coeff 0 = h.coeff 0 := by
        have hcd : h.coeff h.natDegree = 1 := hh_mon.coeff_natDegree
        have hc'd : h'.coeff h.natDegree = 1 := hd_eq ▸ hh'_mon.coeff_natDegree
        have hd2 : h.natDegree ≤ 2 := hh_deg
        interval_cases h.natDegree
        · rw [hcd, hc'd]
        · have h01' : h.coeff 0 * h'.coeff 1 - h.coeff 1 * h'.coeff 0 = 0 := h01
          rw [hcd, hc'd, mul_one, one_mul] at h01'; exact (sub_eq_zero.mp h01').symm
        · have h02' : h.coeff 0 * h'.coeff 2 - h.coeff 2 * h'.coeff 0 = 0 := h02
          rw [hcd, hc'd, mul_one, one_mul] at h02'; exact (sub_eq_zero.mp h02').symm
      have hc1_eq : h'.coeff 1 = h.coeff 1 := by
        have hcd : h.coeff h.natDegree = 1 := hh_mon.coeff_natDegree
        have hc'd : h'.coeff h.natDegree = 1 := hd_eq ▸ hh'_mon.coeff_natDegree
        have hd2 : h.natDegree ≤ 2 := hh_deg
        interval_cases hd_val : h.natDegree
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        · rw [hcd, hc'd]
        · have h12' : h.coeff 1 * h'.coeff 2 - h.coeff 2 * h'.coeff 1 = 0 := h12
          rw [hcd, hc'd, mul_one, one_mul] at h12'; exact (sub_eq_zero.mp h12').symm
      have hc2_eq : h'.coeff 2 = h.coeff 2 := by
        have hcd : h.coeff h.natDegree = 1 := hh_mon.coeff_natDegree
        have hc'd : h'.coeff h.natDegree = 1 := hd_eq ▸ hh'_mon.coeff_natDegree
        have hd2 : h.natDegree ≤ 2 := hh_deg
        interval_cases hd_val : h.natDegree
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        · rw [hcd, hc'd]
      ext j
      rcases le_or_gt j 2 with hj | hj
      · interval_cases j <;> assumption
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hh'_deg.trans_lt hj),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hh_deg.trans_lt hj)]
    have r1 : m₀₁ * x.1.coeff 0 - m₁₂ * x.1.coeff 2 = 0 := by
      dsimp [m₀₁, m₁₂]; linear_combination h'.coeff 1 * e1 - h.coeff 1 * e3
    have r2 : m₀₁ * x.1.coeff 1 - m₁₂ * x.1.coeff 3 = 0 := by
      dsimp [m₀₁, m₁₂]; linear_combination h'.coeff 1 * e2 - h.coeff 1 * e4
    have r3 : m₀₁ * x.1.coeff 1 + m₀₂ * x.1.coeff 2 = 0 := by
      dsimp [m₀₁, m₀₂]; linear_combination -h'.coeff 0 * e1 + h.coeff 0 * e3
    have r4 : m₀₁ * x.1.coeff 2 + m₀₂ * x.1.coeff 3 = 0 := by
      dsimp [m₀₁, m₀₂]; linear_combination -h'.coeff 0 * e2 + h.coeff 0 * e4
    have r5 : m₀₂ * x.1.coeff 0 + m₁₂ * x.1.coeff 1 = 0 := by
      dsimp [m₀₂, m₁₂]; linear_combination h'.coeff 2 * e1 - h.coeff 2 * e3
    have r6 : m₀₂ * x.1.coeff 1 + m₁₂ * x.1.coeff 2 = 0 := by
      dsimp [m₀₂, m₁₂]; linear_combination h'.coeff 2 * e2 - h.coeff 2 * e4
    set Δ₀ : F := x.1.coeff 0 * x.1.coeff 2 - x.1.coeff 1 ^ 2
    set Δ₁ : F := x.1.coeff 0 * x.1.coeff 3 - x.1.coeff 1 * x.1.coeff 2
    set Δ₂ : F := x.1.coeff 1 * x.1.coeff 3 - x.1.coeff 2 ^ 2
    suffices hΔ : Δ₀ = 0 ∧ Δ₁ = 0 ∧ Δ₂ = 0 by
      dsimp [Δ₀, Δ₁, Δ₂] at hΔ
      exact ⟨sub_eq_zero.mp hΔ.1, sub_eq_zero.mp hΔ.2.1, sub_eq_zero.mp hΔ.2.2⟩
    by_cases hm01 : m₀₁ ≠ 0
    · refine ⟨mul_left_cancel₀ hm01 ?_, mul_left_cancel₀ hm01 ?_, mul_left_cancel₀ hm01 ?_⟩
      · dsimp [Δ₀]; linear_combination x.1.coeff 2 * r1 - x.1.coeff 1 * r3 + x.1.coeff 2 * r6
      · dsimp [Δ₁]; linear_combination x.1.coeff 3 * r1 - x.1.coeff 2 * r2
      · dsimp [Δ₂]; linear_combination x.1.coeff 3 * r3 - x.1.coeff 2 * r4
    · push Not at hm01
      by_cases hm02 : m₀₂ ≠ 0
      · refine ⟨mul_left_cancel₀ hm02 ?_, mul_left_cancel₀ hm02 ?_, mul_left_cancel₀ hm02 ?_⟩
        · dsimp [Δ₀]; linear_combination x.1.coeff 2 * r5 - x.1.coeff 1 * r6
        · dsimp [Δ₁]; linear_combination x.1.coeff 3 * r5 + x.1.coeff 1 * r2 - x.1.coeff 1 * r3
        · dsimp [Δ₂]; linear_combination x.1.coeff 1 * r4 - x.1.coeff 2 * r3
      · push Not at hm02
        have hm12 : m₁₂ ≠ 0 := fun h12 ↦ hm_not_all ⟨hm01, hm02, h12⟩
        refine ⟨mul_left_cancel₀ hm12 ?_, mul_left_cancel₀ hm12 ?_, mul_left_cancel₀ hm12 ?_⟩
        · dsimp [Δ₀]; linear_combination x.1.coeff 0 * r6 - x.1.coeff 1 * r5
        · dsimp [Δ₁]; linear_combination -x.1.coeff 0 * r2 + x.1.coeff 1 * r1
        · dsimp [Δ₂]; linear_combination -x.1.coeff 1 * r2 + x.1.coeff 1 * r3 - x.1.coeff 2 * r6
  let geomVec : F × F → Polynomial.degreeLT F 4 := fun p ↦
    (Polynomial.degreeLTEquiv F 4).symm ![p.1, p.1 * p.2, p.1 * p.2 ^ 2, p.1 * p.2 ^ 3]
  let tailVec : F → Polynomial.degreeLT F 4 := fun c ↦
    (Polynomial.degreeLTEquiv F 4).symm ![0, 0, 0, c]
  let R : Finset F := h.roots.toFinset
  have hR_card : R.card ≤ h.natDegree :=
    (Multiset.toFinset_card_le h.roots).trans (Polynomial.card_roots' h)
  have hSh_decomp : ∀ x ∈ Sh,
      (x.1.coeff 0 = 0 ∧ x = tailVec (x.1.coeff 3)) ∨
      (x.1.coeff 0 ≠ 0 ∧ x.1.coeff 1 / x.1.coeff 0 ∈ R ∧
        x = geomVec (x.1.coeff 0, x.1.coeff 1 / x.1.coeff 0)) := by
    intro x hx
    obtain ⟨h02, h03, h13⟩ := hminors x hx
    have hxK :=
      (mem_circulantKernel_iff F hh_deg).mp (Set.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
    have e1 : h.coeff 0 * x.1.coeff 0 + h.coeff 1 * x.1.coeff 1 + h.coeff 2 * x.1.coeff 2 = 0 := by
      simpa [Finset.sum_range_succ, add_assoc] using hxK 0
    rcases eq_or_ne (x.1.coeff 0) 0 with hx0 | hx0
    · left
      have hx1 : x.1.coeff 1 = 0 := eq_zero_of_pow_eq_zero (by rw [← h02, hx0, zero_mul])
      have hx2 : x.1.coeff 2 = 0 := eq_zero_of_pow_eq_zero (by rw [← h13, hx1, zero_mul])
      refine ⟨hx0, (Polynomial.degreeLTEquiv F 4).injective ?_⟩
      ext i
      rw [LinearEquiv.apply_symm_apply]
      fin_cases i <;> simp [Polynomial.degreeLTEquiv, hx0, hx1, hx2]
    · right
      let α : F := x.1.coeff 1 / x.1.coeff 0
      have hx1 : x.1.coeff 1 = x.1.coeff 0 * α := by dsimp [α]; field_simp
      have hx2 : x.1.coeff 2 = x.1.coeff 0 * α ^ 2 :=
        mul_left_cancel₀ hx0 (by rw [h02, hx1]; ring)
      have hx3 : x.1.coeff 3 = x.1.coeff 0 * α ^ 3 :=
        mul_left_cancel₀ hx0 (by rw [h03, hx1, hx2]; ring)
      have heval : h.eval α = 0 := by
        have hsum : h.eval α = h.coeff 0 + h.coeff 1 * α + h.coeff 2 * α ^ 2 := by
          rw [h.eval_eq_sum_range' (Nat.lt_succ_of_le hh_deg)]
          simp [Finset.sum_range_succ, add_assoc]
        apply mul_left_cancel₀ hx0
        rw [mul_zero, hsum]
        linear_combination e1 - h.coeff 1 * hx1 - h.coeff 2 * hx2
      have hαR : α ∈ R := by
        simp only [R, Multiset.mem_toFinset, Polynomial.mem_roots hh_mon.ne_zero]
        exact heval
      refine ⟨hx0, hαR, (Polynomial.degreeLTEquiv F 4).injective ?_⟩
      ext i
      rw [LinearEquiv.apply_symm_apply]
      have hgeom : Polynomial.degreeLTEquiv F 4 (geomVec (x.1.coeff 0, α)) =
          ![x.1.coeff 0, x.1.coeff 0 * α, x.1.coeff 0 * α ^ 2, x.1.coeff 0 * α ^ 3] :=
        LinearEquiv.apply_symm_apply _ _
      have hi := congrFun hgeom i
      fin_cases i <;> simp_all [Polynomial.degreeLTEquiv]
  have hSh_card : Sh.card ≤ 2 * q - 1 := by
    let G : Finset (Polynomial.degreeLT F 4) :=
      ((Finset.univ.erase (0 : F)) ×ˢ R).image geomVec
    have hG_card : G.card ≤ (q - 1) * R.card := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    rcases eq_or_lt_of_le hh_deg with hd2 | hd1
    · have hsub : Sh ⊆ insert 0 G := by
        intro x hx
        rcases hSh_decomp x hx with ⟨hx0, htail⟩ | ⟨hx0, hα, hgeom⟩
        · have hxK := (mem_circulantKernel_iff F hh_deg).mp
            (Set.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
          have e2 : h.coeff 0 * x.1.coeff 1 + h.coeff 1 * x.1.coeff 2 +
              h.coeff 2 * x.1.coeff 3 = 0 := by
            simpa [Finset.sum_range_succ, add_assoc] using hxK 1
          obtain ⟨h02, -, h13⟩ := hminors x hx
          have hx1 : x.1.coeff 1 = 0 := eq_zero_of_pow_eq_zero (by rw [← h02, hx0, zero_mul])
          have hx2 : x.1.coeff 2 = 0 := eq_zero_of_pow_eq_zero (by rw [← h13, hx1, zero_mul])
          have hc2 : h.coeff 2 = 1 := hd2 ▸ hh_mon.coeff_natDegree
          have hx3 : x.1.coeff 3 = 0 := by rw [hx1, hx2, hc2] at e2; simpa using e2
          rw [htail, hx3]
          apply Finset.mem_insert.mpr; left
          apply (Polynomial.degreeLTEquiv F 4).injective
          ext i
          rw [LinearEquiv.apply_symm_apply]
          fin_cases i <;> simp [Polynomial.degreeLTEquiv]
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨(x.1.coeff 0, x.1.coeff 1 / x.1.coeff 0),
              Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩, hα⟩,
              hgeom.symm⟩)
      have hcard_le : Sh.card ≤ 1 + (q - 1) * 2 :=
        (Finset.card_le_card hsub).trans ((Finset.card_insert_le 0 G).trans
          (by have := hG_card.trans (Nat.mul_le_mul_left (q - 1) (hR_card.trans_eq hd2)); omega))
      omega
    · let T : Finset (Polynomial.degreeLT F 4) := Finset.univ.image tailVec
      have hT_card : T.card ≤ q := Finset.card_image_le.trans (by simp [q])
      have hsub : Sh ⊆ T ∪ G := by
        intro x hx
        rcases hSh_decomp x hx with ⟨_, htail⟩ | ⟨hx0, hα, hgeom⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x.1.coeff 3, Finset.mem_univ _,
            htail.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(x.1.coeff 0, x.1.coeff 1 / x.1.coeff 0),
              Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩, hα⟩,
              hgeom.symm⟩)
      have hR1 : R.card ≤ 1 := hR_card.trans (Nat.lt_succ_iff.mp hd1)
      have hcard_le : Sh.card ≤ q + (q - 1) * 1 :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le T G).trans
          (Nat.add_le_add hT_card (hG_card.trans (Nat.mul_le_mul_left _ hR1))))
      omega
  have hSh_sub : Sh ⊆ Kh := Finset.filter_subset _ _
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSh_sub, hKh_card]
  have hsq : (q - 1) ^ 2 + (2 * q - 1) = q ^ 2 := by
    zify [hq2, show 1 ≤ 2 * q by omega, show 1 ≤ q by omega]; ring
  have h2q : Sh.card ≤ 2 * q - 1 := hSh_card
  have hsub_le : q ^ 2 - (2 * q - 1) ≤ q ^ 2 - Sh.card := Nat.sub_le_sub_left h2q (q ^ 2)
  have hdiff_eq : q ^ 2 - (2 * q - 1) = (q - 1) ^ 2 := by omega
  exact hdiff_eq ▸ hsub_le

/-- Any $k = 2$ covering family of nonzero polynomials of degree at most $2$ has monic
normalization equal to the full standard monic family of degree at most $2$. -/
lemma monicFamily_eq_standardMonicFamily_of_deg_two {F : Type*} [Field F] [Fintype F]
    {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ 2)
    (hlt : loneliness F cF < (Fintype.card F : ℝ) ^ (-2 : ℤ)) :
    monicFamily F cF = standardMonicFamily F 2 := by
  classical
  have hsub : monicFamily F cF ⊆ standardMonicFamily F 2 := fun g hg ↦ by
    obtain ⟨f, hf, rfl⟩ := mem_monicFamily_iff.mp hg
    exact mem_standardMonicFamily_iff.mpr
      ⟨monic_toMonic (hne f hf), (natDegree_toMonic f).trans_le (hdeg f hf)⟩
  refine Finset.Subset.antisymm hsub fun h hh ↦ ?_
  by_contra hh_not
  have hlt_m : loneliness F (monicFamily F cF) < (Fintype.card F : ℝ) ^ (-2 : ℤ) := by
    rwa [loneliness_monicFamily F hne]
  have hdeg_m : ∀ g ∈ monicFamily F cF, g.natDegree ≤ 2 := fun g hg ↦
    (mem_standardMonicFamily_iff.mp (hsub hg)).2
  have hcov := (loneliness_lt_iff_biUnion_circulantKernel_eq_univ F hdeg_m).mp hlt_m
  have hpriv_pos : 0 < ((circulantKernel F 2 2 h : Set (Polynomial.degreeLT F 4)) \
      ⋃ h' ∈ (standardMonicFamily F 2 : Set F[X]) \ {h},
        (circulantKernel F 2 2 h' : Set (Polynomial.degreeLT F 4))).ncard := by
    have hq2 := two_le_card_field F
    have hge := card_private_vectors_v4_ge hh
    have h1 : 1 ≤ (Fintype.card F - 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    omega
  obtain ⟨x, hx_kh, hx_not⟩ := Set.nonempty_of_ncard_ne_zero hpriv_pos.ne'
  have hx_univ : x ∈ ⋃ g ∈ monicFamily F cF,
      (circulantKernel F 2 2 g : Set (Polynomial.degreeLT F 4)) := by
    rw [hcov]; exact Set.mem_univ x
  obtain ⟨g, hg_mem, hx_kg⟩ := Set.mem_iUnion₂.mp hx_univ
  have hg_er : g ∈ (standardMonicFamily F 2 : Set F[X]) \ {h} :=
    ⟨hsub hg_mem, fun heq ↦ hh_not (Set.mem_singleton_iff.mp heq ▸ hg_mem)⟩
  exact hx_not (Set.mem_biUnion hg_er hx_kg)

private lemma card_add_one_le_maxCodimFourSunflower_standard_two (F : Type*) [Field F]
    [Fintype F] :
    Fintype.card F + 1 ≤ maxCodimFourSunflower F 2 (standardMonicFamily F 2) := by
  classical
  let sqPoly : F → F[X] := fun α ↦ (Polynomial.X - Polynomial.C α) ^ 2
  have hsq_monic : ∀ α : F, (sqPoly α).Monic := fun α ↦ (Polynomial.monic_X_sub_C α).pow 2
  have hsq_deg : ∀ α : F, (sqPoly α).natDegree = 2 := fun α ↦ by
    dsimp [sqPoly]; rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hsq_inj : Function.Injective sqPoly := fun α β heq ↦ by
    have hev := congrArg (Polynomial.eval β) heq
    simp only [sqPoly, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow (by omega : 2 ≠ 0)] at hev
    exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hev)).symm
  let Pset : Finset F[X] := insert 1 (Finset.univ.image sqPoly)
  have h1_not : (1 : F[X]) ∉ Finset.univ.image sqPoly := by
    intro hmem
    obtain ⟨α, -, hα⟩ := Finset.mem_image.mp hmem
    have hd := congrArg Polynomial.natDegree hα
    rw [hsq_deg α, Polynomial.natDegree_one] at hd; omega
  have hPset_sub : Pset ⊆ standardMonicFamily F 2 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact mem_standardMonicFamily_iff.mpr ⟨Polynomial.monic_one, by simp⟩
    · obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hp'
      exact mem_standardMonicFamily_iff.mpr ⟨hsq_monic α, (hsq_deg α).le⟩
  have hPset_card : Pset.card = Fintype.card F + 1 := by
    rw [Finset.card_insert_of_notMem h1_not, Finset.card_image_of_injective _ hsq_inj,
      Finset.card_univ, add_comm]
  let S : Finset (Submodule F (Polynomial.degreeLT F 4)) := Pset.image (circulantKernel F 2 2)
  have hS_sub : S ⊆ kernelSet F 2 (standardMonicFamily F 2) := by
    rw [kernelSet_def]; exact Finset.image_subset_image hPset_sub
  have hS_card : S.card = Fintype.card F + 1 := by
    rw [← hPset_card]
    exact Finset.card_image_iff.mpr fun f₁ hf₁ f₂ hf₂ heq ↦
      circulantKernel_injOn_monic (by omega)
        (mem_standardMonicFamily_iff.mp (hPset_sub hf₁)).1
        (mem_standardMonicFamily_iff.mp (hPset_sub hf₁)).2
        (mem_standardMonicFamily_iff.mp (hPset_sub hf₂)).1
        (mem_standardMonicFamily_iff.mp (hPset_sub hf₂)).2 heq
  have hsun : IsCodimFourSunflower F 2 S := by
    refine ⟨⊥, ?_, fun K₁ hK₁ K₂ hK₂ hne ↦ ?_⟩
    · rw [natCard_submodule_real, finrank_bot]; norm_num
    · obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hK₁
      obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hK₂
      have hf_ne : f₁ ≠ f₂ := fun h ↦ hne (congrArg _ h)
      have hdisj : circulantBlock F 2 2 f₁ ⊓ circulantBlock F 2 2 f₂ = ⊥ := by
        rw [eq_bot_iff]
        rintro g ⟨hg₁, hg₂⟩
        rw [Submodule.mem_bot]; ext1; change g.1 = 0
        obtain ⟨a₁, ha₁, heq₁⟩ := (mem_circulantBlock_iff F).mp hg₁
        obtain ⟨a₂, ha₂, heq₂⟩ := (mem_circulantBlock_iff F).mp hg₂
        have hmul : f₁ * a₁ = f₂ * a₂ := heq₁.symm.trans heq₂
        have hdeg_lt : ∀ a : F[X], a ∈ Polynomial.degreeLT F 2 → a ≠ 0 → a.natDegree ≤ 1 :=
          fun a ha ha0 ↦ Nat.lt_succ_iff.mp
            ((Polynomial.natDegree_lt_iff_degree_lt ha0).mpr (Polynomial.mem_degreeLT.mp ha))
        rcases Finset.mem_insert.mp hf₁ with rfl | hf₁'
        · rcases Finset.mem_insert.mp hf₂ with rfl | hf₂'
          · exact absurd rfl hf_ne
          · obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp hf₂'
            rw [one_mul] at hmul
            by_contra hg0
            have ha₁0 : a₁ ≠ 0 := fun h0 ↦ hg0 (by rw [heq₁, h0, mul_zero])
            have ha₂0 : a₂ ≠ 0 := fun h0 ↦ ha₁0 (by rw [hmul, h0, mul_zero])
            have hd := congrArg Polynomial.natDegree hmul
            rw [Polynomial.natDegree_mul (hsq_monic β).ne_zero ha₂0, hsq_deg β] at hd
            have := hdeg_lt a₁ ha₁ ha₁0; omega
        · obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hf₁'
          rcases Finset.mem_insert.mp hf₂ with rfl | hf₂'
          · rw [one_mul] at hmul
            by_contra hg0
            have ha₂0 : a₂ ≠ 0 := fun h0 ↦ hg0 (by rw [heq₂, h0, mul_zero])
            have ha₁0 : a₁ ≠ 0 := fun h0 ↦ ha₂0 (by rw [← hmul, h0, mul_zero])
            have hd := congrArg Polynomial.natDegree hmul
            rw [Polynomial.natDegree_mul (hsq_monic α).ne_zero ha₁0, hsq_deg α] at hd
            have := hdeg_lt a₂ ha₂ ha₂0; omega
          · obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp hf₂'
            have hαβ : α ≠ β := fun h ↦ hf_ne (congrArg sqPoly h)
            by_contra hg0
            have ha₂0 : a₂ ≠ 0 := fun h0 ↦ hg0 (by rw [heq₂, h0, mul_zero])
            have hev₁ := congrArg (Polynomial.eval α) hmul
            simp only [sqPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by omega : 2 ≠ 0),
              zero_mul] at hev₁
            have ha₂_root : a₂.IsRoot α :=
              (mul_eq_zero.mp hev₁.symm).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hαβ))
            obtain ⟨c_poly, hc_poly⟩ := Polynomial.dvd_iff_isRoot.mpr ha₂_root
            have hc0 : c_poly ≠ 0 := fun h0 ↦ ha₂0 (by rw [hc_poly, h0, mul_zero])
            have hc_deg : c_poly.natDegree = 0 := by
              have hd := hdeg_lt a₂ ha₂ ha₂0
              rw [hc_poly, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hc0,
                Polynomial.natDegree_X_sub_C] at hd; omega
            have hcancel : (Polynomial.X - Polynomial.C α) * a₁ = sqPoly β * c_poly := by
              apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero α)
              calc (Polynomial.X - Polynomial.C α) * ((Polynomial.X - Polynomial.C α) * a₁)
                  = sqPoly α * a₁ := by dsimp [sqPoly]; ring
                _ = sqPoly β * ((Polynomial.X - Polynomial.C α) * c_poly) := by
                    rw [hmul, hc_poly]
                _ = (Polynomial.X - Polynomial.C α) * (sqPoly β * c_poly) := by ring
            have hev₂ := congrArg (Polynomial.eval α) hcancel
            rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg] at hev₂ hc0
            simp only [sqPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at hev₂
            exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hαβ))
              (Polynomial.C_ne_zero.mp hc0) hev₂.symm
      have hsup_top : circulantBlock F 2 2 f₁ ⊔ circulantBlock F 2 2 f₂ = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
          (circulantBlock F 2 2 f₁) (circulantBlock F 2 2 f₂)
        change Module.finrank F ↥(circulantBlock F 2 2 f₁ ⊔ circulantBlock F 2 2 f₂) +
            Module.finrank F ↥(circulantBlock F 2 2 f₁ ⊓ circulantBlock F 2 2 f₂) =
          Module.finrank F ↥(circulantBlock F 2 2 f₁) +
            Module.finrank F ↥(circulantBlock F 2 2 f₂) at hgrass
        rw [hdisj, finrank_bot, add_zero,
          finrank_circulantBlock F (mem_standardMonicFamily_iff.mp (hPset_sub hf₁)).1.ne_zero
            (mem_standardMonicFamily_iff.mp (hPset_sub hf₁)).2,
          finrank_circulantBlock F (mem_standardMonicFamily_iff.mp (hPset_sub hf₂)).1.ne_zero
            (mem_standardMonicFamily_iff.mp (hPset_sub hf₂)).2] at hgrass
        rw [finrank_degreeLT]; exact hgrass
      rw [circulantKernel_def, circulantKernel_def, ← perpSubspace_sup, hsup_top, perpSubspace_top]
  rw [← hS_card]
  exact card_le_maxCodimFourSunflower hS_sub hsun

/-- Any $k = 2$ covering family of nonzero polynomials of degree at most $D$ satisfies $2 \le D$. -/
lemma two_le_deg_of_covering_two {F : Type*} [Field F] [Fintype F] {D : ℕ}
    {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hlt : loneliness F cF < (Fintype.card F : ℝ) ^ (-2 : ℤ)) : 2 ≤ D := by
  by_contra hD
  push Not at hD
  have hsub : monicFamily F cF ⊆ standardMonicFamily F 1 := fun g hg ↦ by
    obtain ⟨f, hf, rfl⟩ := mem_monicFamily_iff.mp hg
    exact mem_standardMonicFamily_iff.mpr
      ⟨monic_toMonic (hne f hf), (natDegree_toMonic f).trans_le (by have := hdeg f hf; omega)⟩
  have hlt_m : loneliness F (monicFamily F cF) < (Fintype.card F : ℝ) ^ (-2 : ℤ) := by
    rwa [loneliness_monicFamily F hne]
  have hne_m : ∀ g ∈ monicFamily F cF, g ≠ 0 := fun g hg ↦
    (mem_standardMonicFamily_iff.mp (hsub hg)).1.ne_zero
  have hmin := (coveringMinCard_bounds (F := F) (k := 2) (by omega)).1
  have hle1 := coveringMinCard_le_of_loneliness_lt hne_m hlt_m
  have hle2 : (monicFamily F cF).card ≤ 1 + Fintype.card F := by
    refine (Finset.card_le_card hsub).trans_eq ?_
    rw [card_standardMonicFamily, projectiveThreshold_succ, projectiveThreshold_zero, pow_one]
  have hq2 := two_le_card_field F
  nlinarith

/-- Whenever a $k = 2$ covering family $\mathcal{F}$ of nonzero polynomials of degree at most $D$
satisfies $\mathrm{maxCodimFourSunflower}(F, D, \mathcal{F}) \le q$, one automatically has
$3 \le D$ and $1 \le \mathrm{maxCodimFourSunflower}(F, D, \mathcal{F})$. -/
theorem three_le_of_covering_of_maxCodimFourSunflower_le {F : Type*} [Field F] [Fintype F]
    {D : ℕ} {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hlt : loneliness F cF < (Fintype.card F : ℝ) ^ (-2 : ℤ))
    (hr : maxCodimFourSunflower F D cF ≤ Fintype.card F) :
    3 ≤ D ∧ 1 ≤ maxCodimFourSunflower F D cF := by
  have hD2 : 2 ≤ D := two_le_deg_of_covering_two hne hdeg hlt
  have hD3 : 3 ≤ D := by
    by_contra hlt3
    have hDeq2 : D = 2 := by omega
    subst hDeq2
    have hm_eq := monicFamily_eq_standardMonicFamily_of_deg_two hne hdeg hlt
    have hr_ge := card_add_one_le_maxCodimFourSunflower_standard_two F
    rw [← hm_eq, maxCodimFourSunflower_monicFamily 2 hne] at hr_ge
    omega
  refine ⟨hD3, ?_⟩
  have hcF_pos : 0 < cF.card :=
    (Nat.zero_le (Fintype.card F ^ 2)).trans_lt
      (card_gt_pow_of_covering F (D := D) (by decide) hne hdeg hlt)
  obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp hcF_pos
  classical
  let K₀ := circulantKernel F D 2 f₀
  have hK₀_mem : K₀ ∈ kernelSet F D cF := mem_kernelSet_iff.mpr ⟨f₀, hf₀, rfl⟩
  have hfinK₀ : Module.finrank F K₀ = D := finrank_circulantKernel F (hne f₀ hf₀) (hdeg f₀ hf₀)
  obtain ⟨C, -, hfinC⟩ := exists_subspace_of_finrank_le K₀ (m := D - 2) (by omega)
  have hsun : IsCodimFourSunflower F D {K₀} := by
    refine ⟨C, ?_, fun K₁ h₁ K₂ h₂ hne' ↦ ?_⟩
    · rw [natCard_submodule_real, hfinC]; congr 1; exact (Int.ofNat_sub (by omega : 2 ≤ D))
    · rw [Finset.mem_singleton] at h₁ h₂; exact absurd (h₁.trans h₂.symm) hne'
  have h1 : ({K₀} : Finset (Submodule F (Polynomial.degreeLT F (D + 2)))).card ≤
      maxCodimFourSunflower F D cF :=
    card_le_maxCodimFourSunflower (Finset.singleton_subset_iff.mpr hK₀_mem) hsun
  rw [Finset.card_singleton] at h1
  exact h1

end KernelSunflowers

end Papers.arxiv_2608_18818
