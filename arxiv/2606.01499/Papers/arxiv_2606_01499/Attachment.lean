module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Akin, "Realizing Arbitrary Depth",
   arXiv:2606.01499v2, https://arxiv.org/abs/2606.01499v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01499.Recurrence

import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Takens Attachment Construction and the Bowen--Sharkovsky Theorem

This module formalizes the Takens attachment construction and characterization of chain
transitivity via $\omega$-limit sets from the first part of Section 3 of Ethan Akin,
*Realizing Arbitrary Depth* (`arXiv:2606.01499v2`):

1. Asymptotic and full asymptotic bi-infinite chains (`IsAsymptoticChain`,
   `IsFullAsymptoticChain`), together with their metric characterizations on compact metric spaces.
2. Equivalence between chain transitivity and the existence of a full asymptotic chain on nonempty
   compact metrizable spaces (`isChainTransitive_of_exists_isFullAsymptoticChain`,
   `isChainTransitive_iff_exists_isFullAsymptoticChain`).
3. The attachment subset `attachmentSet x` in $X \times \mathbb{Z}^*$, its subtype
   `AttachmentSpace x`, the canonical closed embedding `attachmentEmbed` and isolated orbit
   points `attachmentPoint`, and the induced attachment homeomorphism `attachmentHomeo` (valid for
   any asymptotic chain without requiring dense tails).
4. Properties of the attachment dynamical system for a full asymptotic chain: countability,
   identification of $\omega$- and $\alpha$-limit sets of `(x k, k)` with $X \times \{\infty\}$,
   chain transitivity, identification of isolated points with `{(x k, k)}`, and identification of
   the nonwandering set with $X \times \{\infty\}$.
5. Characterization of chain transitivity as topological conjugacy to the restriction on an
   $\omega$-limit set (`isChainTransitive_iff_iso_omegaLimitSet`).

## Main declarations

- `IsAsymptoticChain`, `isAsymptoticChain_iff_metric`, `IsFullAsymptoticChain`,
  `isFullAsymptoticChain_iff_metric`: asymptotic and full asymptotic bi-infinite chains.
- `isChainTransitive_of_exists_isFullAsymptoticChain`,
  `isChainTransitive_iff_exists_isFullAsymptoticChain`: characterization of chain transitivity via
  full asymptotic chains.
- `attachmentSet`, `isClosed_attachmentSet`, `AttachmentSpace`, `attachmentEmbed`,
  `attachmentPoint`, `isClosedEmbedding_attachmentEmbed`, `attachmentHomeo`: Takens attachment
  space and homeomorphism.
- `countable_attachmentSpace`, `omegaLimitSet_attachmentHomeo_attachmentPoint_of_dense`,
  `alphaLimitSet_attachmentHomeo_attachmentPoint_of_dense`,
  `omegaLimitSet_attachmentHomeo_attachmentPoint`,
  `alphaLimitSet_attachmentHomeo_attachmentPoint`, `isChainTransitive_attachmentHomeo`,
  `isolatedPts_attachmentSpace_eq`, `nonwanderingSet_attachmentHomeo_eq`: dynamical properties of
  the attachment system.
- `isChainTransitive_iff_iso_omegaLimitSet`: chain transitivity via $\omega$-limit sets.

## Source correspondence

Corresponds to `Arbitrary_Depth-2026-rev2.tex`:

- `def1.03`: `IsAsymptoticChain`, `isAsymptoticChain_def`, `isAsymptoticChain_iff`,
  `isAsymptoticChain_iff_metric`, `IsFullAsymptoticChain`, `isFullAsymptoticChain_def`,
  `isFullAsymptoticChain_iff`, `isFullAsymptoticChain_iff_metric`.
- `lem1.04`: `isChainTransitive_of_exists_isFullAsymptoticChain`,
  `isChainTransitive_iff_exists_isFullAsymptoticChain`.
- `eq1.11`, `eq1.12`, `eq1.13`: `attachmentSet`, `isClosed_attachmentSet`, `AttachmentSpace`,
  `attachmentEmbed`, `attachmentPoint`, `isClosedEmbedding_attachmentEmbed`, `attachmentHomeo`.
- `theo1.05`: `countable_attachmentSpace`, `omegaLimitSet_attachmentHomeo_attachmentPoint`,
  `alphaLimitSet_attachmentHomeo_attachmentPoint`, `isChainTransitive_attachmentHomeo`,
  `isolatedPts_attachmentSpace_eq`, `nonwanderingSet_attachmentHomeo_eq`.
- `cor1.06`: `isChainTransitive_iff_iso_omegaLimitSet`.

-/

@[expose] public section

namespace Papers.arxiv_2606_01499

open Set Filter TopologicalSpace
open scoped Topology OnePoint Uniformity

universe u

section AsymptoticChains

variable {X : Type*}

/-- A bi-infinite sequence $(x_k)_{k \in \mathbb{Z}}$ in $X$ is an asymptotic chain for
$f : X \to X$ if for every neighborhood $E \in \mathcal{N}^s(\Delta_X)$ of the diagonal,
$(f(x_{k-1}), x_k) \in E$ for all sufficiently large $|k|$. -/
def IsAsymptoticChain [TopologicalSpace X] (f : X → X) (x : ℤ → X) : Prop :=
  ∀ E ∈ 𝓝ˢ (Set.diagonal X), ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) ≤ |k| → (f (x (k - 1)), x k) ∈ E

/-- Definitional unfolding of `IsAsymptoticChain`. -/
lemma isAsymptoticChain_def [TopologicalSpace X] (f : X → X) (x : ℤ → X) :
    IsAsymptoticChain f x =
      (∀ E ∈ 𝓝ˢ (Set.diagonal X), ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) ≤ |k| → (f (x (k - 1)), x k) ∈ E) :=
  rfl

/-- Simp characterization of `IsAsymptoticChain`. -/
@[simp, grind =]
lemma isAsymptoticChain_iff [TopologicalSpace X] {f : X → X} {x : ℤ → X} :
    IsAsymptoticChain f x ↔
      ∀ E ∈ 𝓝ˢ (Set.diagonal X), ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) ≤ |k| → (f (x (k - 1)), x k) ∈ E :=
  Iff.rfl

/-- Metric characterization of `IsAsymptoticChain` on a compact metric space:
$d(f(x_{k-1}), x_k) \to 0$ as $|k| \to \infty$. -/
theorem isAsymptoticChain_iff_metric {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (f : Y → Y) (x : ℤ → Y) :
    IsAsymptoticChain f x ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) ≤ |k| → dist (f (x (k - 1))) (x k) < ε := by
  simp_rw [isAsymptoticChain_iff, nhdsSet_diagonal_eq_uniformity]
  constructor
  · intro h ε hε
    exact h {p : Y × Y | dist p.1 p.2 < ε} (Metric.dist_mem_uniformity hε)
  · intro h E hE
    rcases Metric.mem_uniformity_dist.mp hE with ⟨ε, hε, hεE⟩
    rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun k hk ↦ hεE (hN k hk)⟩

/-- Symmetry of `IsAsymptoticChain` under inversion: if $(x_k)$ is an asymptotic chain for a
homeomorphism $f : X \simeqₜ X$, then $(x_{-k})$ is an asymptotic chain for $f^{-1}$. -/
theorem IsAsymptoticChain.symm [TopologicalSpace X] {f : X ≃ₜ X} {x : ℤ → X}
    (hx : IsAsymptoticChain f x) :
    IsAsymptoticChain f.symm (fun k ↦ x (-k)) := by
  intro E hE
  let h : X × X → X × X := fun p ↦ (f.symm p.2, f.symm p.1)
  have hcont : Continuous h :=
    (f.symm.continuous.comp continuous_snd).prodMk (f.symm.continuous.comp continuous_fst)
  have hF : h ⁻¹' E ∈ 𝓝ˢ (Set.diagonal X) := by
    rcases mem_nhdsSet_iff_exists.mp hE with ⟨U, hUo, hdiagU, hUE⟩
    refine mem_nhdsSet_iff_exists.mpr ⟨h ⁻¹' U, hUo.preimage hcont, fun p hp ↦ ?_,
      preimage_mono hUE⟩
    rcases p with ⟨x₁, x₂⟩
    simp only [Set.mem_diagonal_iff] at hp
    subst hp
    exact hdiagU (Set.mem_diagonal _)
  rcases hx (h ⁻¹' E) hF with ⟨N, hN⟩
  refine ⟨N + 1, fun k hk ↦ ?_⟩
  have hm : (N : ℤ) ≤ |-k + 1| := by
    have htri : |k| - 1 ≤ |-k + 1| := by
      have h1 : |-k| ≤ |-k + 1| + |(-1 : ℤ)| := by
        simpa [sub_eq_add_neg] using abs_add_le (-k + 1) (-1)
      rw [abs_neg] at h1
      linarith [show |(-1 : ℤ)| = 1 by decide]
    omega
  have hmem := hN (-k + 1) hm
  simp only [mem_preimage, h, f.symm_apply_apply] at hmem
  have h1 : -(k - 1) = -k + 1 := by ring
  have h3 : -k + 1 - 1 = -k := by ring
  rw [h3] at hmem
  change (f.symm (x (-(k - 1))), x (-k)) ∈ E
  rwa [h1]

/-- A bi-infinite sequence $(x_k)_{k \in \mathbb{Z}}$ in $X$ is a full asymptotic chain for
$f : X \to X$ if it is an asymptotic chain and both the forward tail $\{x_k \mid k \ge N\}$ and the
backward tail $\{x_k \mid k \le -N\}$ are dense in $X$ for every $N \ge 1$. -/
def IsFullAsymptoticChain [TopologicalSpace X] (f : X → X) (x : ℤ → X) : Prop :=
  IsAsymptoticChain f x ∧
    (∀ N : ℕ, 1 ≤ N → Dense {y : X | ∃ k : ℤ, (N : ℤ) ≤ k ∧ x k = y}) ∧
    (∀ N : ℕ, 1 ≤ N → Dense {y : X | ∃ k : ℤ, k ≤ -(N : ℤ) ∧ x k = y})

/-- Definitional unfolding of `IsFullAsymptoticChain`. -/
lemma isFullAsymptoticChain_def [TopologicalSpace X] (f : X → X) (x : ℤ → X) :
    IsFullAsymptoticChain f x =
      (IsAsymptoticChain f x ∧
        (∀ N : ℕ, 1 ≤ N → Dense {y : X | ∃ k : ℤ, (N : ℤ) ≤ k ∧ x k = y}) ∧
        (∀ N : ℕ, 1 ≤ N → Dense {y : X | ∃ k : ℤ, k ≤ -(N : ℤ) ∧ x k = y})) :=
  rfl

/-- Simp characterization of `IsFullAsymptoticChain`. -/
@[simp, grind =]
lemma isFullAsymptoticChain_iff [TopologicalSpace X] {f : X → X} {x : ℤ → X} :
    IsFullAsymptoticChain f x ↔
      IsAsymptoticChain f x ∧
        (∀ N : ℕ, 1 ≤ N → Dense {y : X | ∃ k : ℤ, (N : ℤ) ≤ k ∧ x k = y}) ∧
        (∀ N : ℕ, 1 ≤ N → Dense {y : X | ∃ k : ℤ, k ≤ -(N : ℤ) ∧ x k = y}) :=
  Iff.rfl

/-- Metric characterization of `IsFullAsymptoticChain` on a compact metric space. -/
theorem isFullAsymptoticChain_iff_metric {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (f : Y → Y) (x : ℤ → Y) :
    IsFullAsymptoticChain f x ↔
      (∀ ε > 0, ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) ≤ |k| → dist (f (x (k - 1))) (x k) < ε) ∧
        (∀ N : ℕ, 1 ≤ N → Dense {y : Y | ∃ k : ℤ, (N : ℤ) ≤ k ∧ x k = y}) ∧
        (∀ N : ℕ, 1 ≤ N → Dense {y : Y | ∃ k : ℤ, k ≤ -(N : ℤ) ∧ x k = y}) := by
  rw [isFullAsymptoticChain_iff, isAsymptoticChain_iff_metric]

end AsymptoticChains

section ChainTransitiveEquiv

private def blockStart (len : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => blockStart len m + (len m + 1)

private lemma blockStart_strictMono (len : ℕ → ℕ) : StrictMono (blockStart len) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [blockStart]
    omega

private lemma le_blockStart (len : ℕ → ℕ) (m : ℕ) : m ≤ blockStart len m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [blockStart]
    omega

private lemma exists_lt_blockStart (len : ℕ → ℕ) (n : ℕ) :
    ∃ m : ℕ, n < blockStart len (m + 1) :=
  ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (le_blockStart len (n + 1))⟩

private noncomputable def natBlockIndex (len : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_lt_blockStart len n)

private lemma natBlockIndex_lt (len : ℕ → ℕ) (n : ℕ) :
    n < blockStart len (natBlockIndex len n + 1) := by
  classical
  exact Nat.find_spec (exists_lt_blockStart len n)

private lemma natBlockIndex_eq_of_bounds {len : ℕ → ℕ} {n m : ℕ}
    (hlo : blockStart len m ≤ n) (hhi : n < blockStart len (m + 1)) :
    natBlockIndex len n = m := by
  classical
  refine le_antisymm (Nat.find_le hhi) ?_
  by_contra hlt
  push Not at hlt
  have hle : blockStart len (natBlockIndex len n + 1) ≤ blockStart len m :=
    (blockStart_strictMono len).monotone hlt
  exact not_lt_of_ge (le_trans hle hlo) (natBlockIndex_lt len n)

private noncomputable def natConcat {Y : Type*} (len : ℕ → ℕ)
    (seq : ∀ m : ℕ, Fin (len m + 1) → Y) (n : ℕ) : Y :=
  seq (natBlockIndex len n) ⟨n - blockStart len (natBlockIndex len n), by
    have h := natBlockIndex_lt len n
    rw [blockStart] at h
    omega⟩

private lemma natConcat_apply {Y : Type*} (len : ℕ → ℕ) (seq : ∀ m : ℕ, Fin (len m + 1) → Y)
    (m : ℕ) (j : Fin (len m + 1)) :
    natConcat len seq (blockStart len m + j.1) = seq m j := by
  let n := blockStart len m + j.1
  have hm_eq : natBlockIndex len n = m := by
    refine natBlockIndex_eq_of_bounds (Nat.le_add_right _ _) ?_
    rw [blockStart]
    exact Nat.add_lt_add_left j.2 (blockStart len m)
  have hfun : ∀ m' : ℕ, m' = m →
      ∀ h' : n - blockStart len m' < len m' + 1,
      seq m' ⟨n - blockStart len m', h'⟩ = seq m j := by
    rintro m' rfl _
    congr 1
    exact Fin.ext (Nat.add_sub_cancel_left (blockStart len m') j.1)
  exact hfun (natBlockIndex len n) hm_eq _

private def zPosNonneg (cLen : ℤ → ℕ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => zPosNonneg cLen m + (cLen (m : ℤ) : ℤ)

private def zPosNeg (cLen : ℤ → ℕ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => zPosNeg cLen m - (cLen (-(m + 1 : ℤ)) : ℤ)

private def zPos (cLen : ℤ → ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then zPosNonneg cLen k.toNat else zPosNeg cLen ((-k).toNat)

private lemma zPos_zero (cLen : ℤ → ℕ) : zPos cLen 0 = 0 := by
  simp [zPos, zPosNonneg]

private lemma zPos_add_one (cLen : ℤ → ℕ) (k : ℤ) :
    zPos cLen (k + 1) = zPos cLen k + (cLen k : ℤ) := by
  by_cases hk : 0 ≤ k
  · have hk1 : 0 ≤ k + 1 := by omega
    have hnat : (k + 1).toNat = k.toNat + 1 := by omega
    have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    simp only [zPos, ite_eq_left hk1, ite_eq_left hk, hnat, zPosNonneg, hk_eq]
  · by_cases hk1 : k + 1 = 0
    · have hkeq : k = -1 := by omega
      subst hkeq
      simp [zPos, zPosNonneg, zPosNeg]
    · have hk1_lt : ¬ 0 ≤ k + 1 := by omega
      let m : ℕ := (-(k + 1)).toNat
      have hm0 : (-(k + 1)).toNat = m := rfl
      have hm1 : (-k).toNat = m + 1 := by omega
      have hk_eq : (-(m + 1 : ℤ)) = k := by omega
      simp only [zPos, ite_eq_right hk1_lt, ite_eq_right hk, hm0, hm1, zPosNeg, hk_eq]
      ring

private lemma zPos_strictMono {cLen : ℤ → ℕ} (hc : ∀ k : ℤ, 1 ≤ cLen k) :
    StrictMono (zPos cLen) :=
  strictMono_int_of_lt_succ fun k ↦ by
    rw [zPos_add_one]
    have hk := hc k
    omega

private lemma le_zPos_nat {cLen : ℤ → ℕ} (hc : ∀ k : ℤ, 1 ≤ cLen k) (n : ℕ) :
    (n : ℤ) ≤ zPos cLen n := by
  induction n with
  | zero => simp [zPos_zero]
  | succ n ih =>
    push_cast
    rw [zPos_add_one]
    have hn := hc n
    omega

private lemma zPos_neg_le {cLen : ℤ → ℕ} (hc : ∀ k : ℤ, 1 ≤ cLen k) (n : ℕ) :
    zPos cLen (-(n : ℤ)) ≤ -(n : ℤ) := by
  induction n with
  | zero => simp [zPos_zero]
  | succ n ih =>
    have hsub : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
    have heq := zPos_add_one cLen (-((n + 1 : ℕ) : ℤ))
    rw [hsub] at heq
    have hn := hc (-((n + 1 : ℕ) : ℤ))
    push_cast at heq ih hn ⊢
    omega

private lemma exists_zPos_bounds {cLen : ℤ → ℕ} (hc : ∀ k : ℤ, 1 ≤ cLen k) (t : ℤ) :
    ∃ k : ℤ, zPos cLen k ≤ t ∧ t < zPos cLen (k + 1) := by
  classical
  by_cases ht : 0 ≤ t
  · have hex : ∃ m : ℕ, t < zPos cLen ((m : ℤ) + 1) :=
      ⟨t.toNat, lt_of_lt_of_le (by omega) (le_zPos_nat hc (t.toNat + 1))⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    cases hm : Nat.find hex with
    | zero => simpa [zPos_zero] using ht
    | succ j =>
      have hlt : j < Nat.find hex := hm ▸ Nat.lt_succ_self j
      have hnot := Nat.find_min hex hlt
      push Not at hnot
      simpa using hnot
  · have ht_lt : t < 0 := lt_of_not_ge ht
    have hex : ∃ m : ℕ, zPos cLen (-(m : ℤ)) ≤ t :=
      ⟨(-t).toNat, le_trans (zPos_neg_le hc (-t).toNat) (by omega)⟩
    have hm_pos : 1 ≤ Nat.find hex := by
      by_contra h0
      have hm0 : Nat.find hex = 0 := by omega
      have h0le := hm0 ▸ Nat.find_spec hex
      rw [Nat.cast_zero, neg_zero, zPos_zero] at h0le
      omega
    refine ⟨-(Nat.find hex : ℤ), Nat.find_spec hex, ?_⟩
    have hnot := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at hnot
    have heq : -(Nat.find hex : ℤ) + 1 = -((Nat.find hex - 1 : ℕ) : ℤ) := by omega
    rwa [heq]

private lemma zPos_block_unique {cLen : ℤ → ℕ} (hc : ∀ k : ℤ, 1 ≤ cLen k) {t k₁ k₂ : ℤ}
    (h₁ : zPos cLen k₁ ≤ t ∧ t < zPos cLen (k₁ + 1))
    (h₂ : zPos cLen k₂ ≤ t ∧ t < zPos cLen (k₂ + 1)) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : zPos cLen (k₁ + 1) ≤ zPos cLen k₂ := (zPos_strictMono hc).monotone (by omega)
    omega
  · have hle : zPos cLen (k₂ + 1) ≤ zPos cLen k₁ := (zPos_strictMono hc).monotone (by omega)
    omega

private noncomputable def zBlockIndex {cLen : ℤ → ℕ} (hc : ∀ k : ℤ, 1 ≤ cLen k) (t : ℤ) : ℤ :=
  Classical.choose (exists_zPos_bounds hc t)

private lemma zBlockIndex_bounds {cLen : ℤ → ℕ} (hc : ∀ k : ℤ, 1 ≤ cLen k) (t : ℤ) :
    zPos cLen (zBlockIndex hc t) ≤ t ∧ t < zPos cLen (zBlockIndex hc t + 1) :=
  Classical.choose_spec (exists_zPos_bounds hc t)

private lemma zBlockIndex_eq_of_bounds {cLen : ℤ → ℕ} (hc : ∀ k : ℤ, 1 ≤ cLen k) {k t : ℤ}
    (hlo : zPos cLen k ≤ t) (hhi : t < zPos cLen (k + 1)) :
    zBlockIndex hc t = k :=
  zPos_block_unique hc (zBlockIndex_bounds hc t) ⟨hlo, hhi⟩

private noncomputable def zChainConcat {Y : Type*} (cLen : ℤ → ℕ)
    (hc : ∀ k : ℤ, 1 ≤ cLen k) (cSeq : ∀ k : ℤ, Fin (cLen k + 1) → Y) (t : ℤ) : Y :=
  cSeq (zBlockIndex hc t) ⟨(t - zPos cLen (zBlockIndex hc t)).toNat, by
    have hk := (zBlockIndex_bounds hc t).2
    rw [zPos_add_one] at hk
    omega⟩

private lemma zChainConcat_apply {Y : Type*} (cLen : ℤ → ℕ)
    (hc : ∀ k : ℤ, 1 ≤ cLen k) (cSeq : ∀ k : ℤ, Fin (cLen k + 1) → Y)
    {k t : ℤ} (hlo : zPos cLen k ≤ t) (hhi : t < zPos cLen (k + 1)) :
    zChainConcat cLen hc cSeq t =
      cSeq k ⟨(t - zPos cLen k).toNat, by rw [zPos_add_one] at hhi; omega⟩ := by
  have huniq : zBlockIndex hc t = k := zBlockIndex_eq_of_bounds hc hlo hhi
  have hfun : ∀ k' : ℤ, k' = k →
      ∀ h' : (t - zPos cLen k').toNat < cLen k' + 1,
      cSeq k' ⟨(t - zPos cLen k').toNat, h'⟩ =
        cSeq k ⟨(t - zPos cLen k).toNat, by rw [zPos_add_one] at hhi; omega⟩ := by
    rintro _ rfl _
    rfl
  dsimp only [zChainConcat]
  exact hfun (zBlockIndex hc t) huniq _

private lemma isChainTransitive_of_isFullAsymptoticChain_metric {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] {f : Y ≃ₜ Y} {x : ℤ → Y} (hx : IsFullAsymptoticChain f x) :
    IsChainTransitive f := by
  rw [isChainTransitive_iff_metric]
  intro y₁ y₂ ε hε
  have hf_unif : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  rcases Metric.uniformContinuous_iff.mp hf_unif (ε / 2) (by positivity) with ⟨δ, hδpos, hδ⟩
  let η : ℝ := min δ (ε / 2)
  have hηpos : 0 < η := lt_min hδpos (by positivity)
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη_le_half : η ≤ ε / 2 := min_le_right _ _
  rcases (isAsymptoticChain_iff_metric f x).mp hx.1 η hηpos with ⟨N₀, hN₀⟩
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  rcases (hx.2.1 N hN1).exists_mem_open Metric.isOpen_ball ⟨y₁, Metric.mem_ball_self hηpos⟩ with
    ⟨z₁, ⟨k₁, hk₁N, rfl⟩, hz₁_ball⟩
  let M : ℕ := Int.toNat (k₁ + 3)
  have hM1 : 1 ≤ M := by omega
  rcases (hx.2.1 M hM1).exists_mem_open Metric.isOpen_ball ⟨y₂, Metric.mem_ball_self hηpos⟩ with
    ⟨z₂, ⟨k₂, hk₂M, rfl⟩, hz₂_ball⟩
  have hk₁k₂ : k₁ + 3 ≤ k₂ := by omega
  let n : ℕ := (k₂ - k₁).toNat
  have hn3 : 3 ≤ n := by omega
  have hkn : k₁ + (n : ℤ) = k₂ := by omega
  let s : Fin (n + 1) → Y := fun j ↦
    if j = 0 then y₁ else if j = Fin.last n then y₂ else x (k₁ + (j.1 : ℤ))
  have hne0 : (Fin.last n : Fin (n + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at this; omega
  refine ⟨n, by omega, s, by simp [s], by simp [s, hne0], fun i ↦ ?_⟩
  · have hchain : ∀ m : ℤ, (N : ℤ) ≤ m → dist (f (x (m - 1))) (x m) < η := fun m hm ↦
      hN₀ m (le_trans (by exact_mod_cast le_max_left N₀ 1) (le_trans hm (le_abs_self m)))
    by_cases hi0 : i.1 = 0
    · have hcast0 : i.castSucc = 0 := Fin.ext hi0
      have hsucc_nelast : i.succ ≠ Fin.last n := by
        intro h; have := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_last] at this; omega
      have hcast_eq : s i.castSucc = y₁ := by simp [s, hcast0]
      have hsucc_eq : s i.succ = x (k₁ + 1) := by
        simp only [s, ite_eq_right (Fin.succ_ne_zero i), ite_eq_right hsucc_nelast, Fin.val_succ,
          hi0, zero_add, Nat.cast_one]
      rw [hcast_eq, hsucc_eq]
      have hd1 : dist (f y₁) (f (x k₁)) < ε / 2 :=
        hδ (lt_of_lt_of_le (by simpa [dist_comm] using Metric.mem_ball.mp hz₁_ball) hη_le_δ)
      have hd2 : dist (f (x k₁)) (x (k₁ + 1)) < ε / 2 := by
        have h1 := hchain (k₁ + 1) (by omega)
        simpa [add_sub_cancel_right] using lt_of_lt_of_le h1 hη_le_half
      linarith [dist_triangle (f y₁) (f (x k₁)) (x (k₁ + 1))]
    · have hcast_ne0 : i.castSucc ≠ 0 := fun h ↦
        hi0 (by simpa only [Fin.val_castSucc, Fin.val_zero] using congrArg Fin.val h)
      have hcast_nelast : i.castSucc ≠ Fin.last n := fun h ↦ by
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        exact Nat.ne_of_lt i.2 hv
      have hcast_eq : s i.castSucc = x (k₁ + (i.1 : ℤ)) := by
        simp only [s, ite_eq_right hcast_ne0, ite_eq_right hcast_nelast, Fin.val_castSucc]
      by_cases hilast : i.1 + 1 = n
      · have hsucc_last : i.succ = Fin.last n := Fin.ext hilast
        have hsucc_eq : s i.succ = y₂ := by simp [s, hsucc_last, hne0]
        rw [hcast_eq, hsucc_eq]
        have hd1 : dist (f (x (k₁ + (i.1 : ℤ)))) (x k₂) < ε / 2 := by
          have h1 := hchain k₂ (by omega)
          have hsub : k₂ - 1 = k₁ + (i.1 : ℤ) := by omega
          rw [hsub] at h1
          exact lt_of_lt_of_le h1 hη_le_half
        have hd2 : dist (x k₂) y₂ < ε / 2 :=
          lt_of_lt_of_le (Metric.mem_ball.mp hz₂_ball) hη_le_half
        linarith [dist_triangle (f (x (k₁ + (i.1 : ℤ)))) (x k₂) y₂]
      · have hsucc_nelast : i.succ ≠ Fin.last n := fun h ↦
          hilast (by simpa only [Fin.val_succ, Fin.val_last] using congrArg Fin.val h)
        have hsucc_eq : s i.succ = x (k₁ + (i.1 : ℤ) + 1) := by
          simp only [s, ite_eq_right (Fin.succ_ne_zero i), ite_eq_right hsucc_nelast, Fin.val_succ]
          congr 1; push_cast; ring
        rw [hcast_eq, hsucc_eq]
        have h1 := hchain (k₁ + (i.1 : ℤ) + 1) (by omega)
        have hsub : k₁ + (i.1 : ℤ) + 1 - 1 = k₁ + (i.1 : ℤ) := by ring
        rw [hsub] at h1
        exact lt_trans h1 (lt_of_le_of_lt hη_le_half (half_lt_self hε))

private lemma exists_isFullAsymptoticChain_of_isChainTransitive_metric {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [Nonempty Y] {f : Y ≃ₜ Y} (hf : IsChainTransitive f) :
    ∃ x : ℤ → Y, IsFullAsymptoticChain f x := by
  classical
  have htb : TotallyBounded (Set.univ : Set Y) := isCompact_univ.totallyBounded
  have hblock : ∀ m : ℕ, ∃ (L : ℕ) (a : Fin (L + 1) → Y),
      ∀ z : Y, ∃ j : Fin (L + 1), dist z (a j) < 1 / ((m : ℝ) + 1) := by
    intro m
    rcases Metric.finite_approx_of_totallyBounded htb (1 / ((m : ℝ) + 1)) (by positivity) with
      ⟨t, _, htfin, htcover⟩
    have hft : Fintype t := htfin.fintype
    have htne : t.Nonempty := by
      rcases ‹Nonempty Y› with ⟨z₀⟩
      have hz₀ := htcover (mem_univ z₀)
      rw [mem_iUnion₂] at hz₀
      rcases hz₀ with ⟨w, hwt, _⟩
      exact ⟨w, hwt⟩
    have hcard : 0 < Fintype.card t := Fintype.card_pos_iff.mpr htne.to_subtype
    let L : ℕ := Fintype.card t - 1
    have hcard_eq : Fintype.card t = L + 1 := (Nat.sub_add_cancel hcard).symm
    let eqv : Fin (L + 1) ≃ t :=
      (Fin.castOrderIso hcard_eq.symm).toEquiv.trans (Fintype.equivFin t).symm
    refine ⟨L, fun j ↦ (eqv j).1, fun z ↦ ?_⟩
    have hz := htcover (mem_univ z)
    rw [mem_iUnion₂] at hz
    rcases hz with ⟨w, hwt, hzw⟩
    refine ⟨eqv.symm ⟨w, hwt⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply] using Metric.mem_ball.mp hzw
  choose len b hb using hblock
  let y : ℤ → Y := fun k ↦ natConcat len b k.natAbs
  have hy_dense_pos : ∀ N : ℕ, Dense {z : Y | ∃ k : ℤ, (N : ℤ) ≤ k ∧ y k = z} := by
    intro N
    rw [Metric.dense_iff]
    intro z ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    let m := max M N
    rcases hb m z with ⟨j, hj⟩
    have hkm : (N : ℤ) ≤ ((blockStart len m + j.1 : ℕ) : ℤ) := by
      have h1 : N ≤ m := le_max_right M N
      have h2 : m ≤ blockStart len m := le_blockStart len m
      omega
    have hnat : ((blockStart len m + j.1 : ℕ) : ℤ).natAbs = blockStart len m + j.1 :=
      Int.natAbs_natCast _
    refine ⟨y (blockStart len m + j.1 : ℕ), ?_, ⟨(blockStart len m + j.1 : ℕ), hkm, rfl⟩⟩
    rw [Metric.mem_ball]
    dsimp only [y]
    rw [hnat, natConcat_apply, dist_comm]
    have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
      gcongr; exact le_max_left M N
    have h2 : (1 : ℝ) / ((M : ℝ) + 1) < ε := by simpa using hM
    exact lt_trans hj (lt_of_le_of_lt h1 h2)
  have hy_dense_neg : ∀ N : ℕ, Dense {z : Y | ∃ k : ℤ, k ≤ -(N : ℤ) ∧ y k = z} := by
    intro N
    refine (hy_dense_pos N).mono ?_
    rintro z ⟨k, hk, rfl⟩
    refine ⟨-k, by omega, ?_⟩
    dsimp only [y]
    rw [Int.natAbs_neg]
  have hchain : ∀ k : ℤ, ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → Y,
      s 0 = y k ∧ s (Fin.last n) = y (k + 1) ∧
        ∀ i : Fin n, dist (f (s i.castSucc)) (s i.succ) < 1 / ((|k| : ℝ) + 1) :=
    fun k ↦ (isChainTransitive_iff_metric f).mp hf (y k) (y (k + 1))
      (1 / ((|k| : ℝ) + 1)) (by positivity)
  choose cLen hchain' using hchain
  let hcLen : ∀ k : ℤ, 1 ≤ cLen k := fun k ↦ (hchain' k).1
  have hchain'' : ∀ k : ℤ, ∃ s : Fin (cLen k + 1) → Y,
      s 0 = y k ∧ s (Fin.last (cLen k)) = y (k + 1) ∧
        ∀ i : Fin (cLen k), dist (f (s i.castSucc)) (s i.succ) < 1 / ((|k| : ℝ) + 1) :=
    fun k ↦ (hchain' k).2
  choose cSeq hcSeqSpec using hchain''
  let hcSeq0 : ∀ k : ℤ, cSeq k 0 = y k := fun k ↦ (hcSeqSpec k).1
  let hcSeqLast : ∀ k : ℤ, cSeq k (Fin.last (cLen k)) = y (k + 1) := fun k ↦ (hcSeqSpec k).2.1
  let hcSeqStep : ∀ k : ℤ, ∀ i : Fin (cLen k),
      dist (f (cSeq k i.castSucc)) (cSeq k i.succ) < 1 / ((|k| : ℝ) + 1) :=
    fun k ↦ (hcSeqSpec k).2.2
  let x : ℤ → Y := zChainConcat cLen hcLen cSeq
  refine ⟨x, (isFullAsymptoticChain_iff_metric f x).mpr ⟨?_, ?_, ?_⟩⟩
  · intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    let B : ℕ := max (zPos cLen (M : ℤ)).natAbs (zPos cLen (-(M : ℤ))).natAbs
    refine ⟨B + 2, fun t ht ↦ ?_⟩
    rcases exists_zPos_bounds hcLen (t - 1) with ⟨k, hk_lo, hk_hi⟩
    have hMk : (M : ℤ) ≤ |k| := by
      by_contra hlt
      have hk_range : -(M : ℤ) ≤ k ∧ k + 1 ≤ (M : ℤ) := by
        have h1 : |k| < (M : ℤ) := by omega
        have h2 := abs_lt.mp h1
        omega
      have hlo : zPos cLen (-(M : ℤ)) ≤ t - 1 :=
        le_trans ((zPos_strictMono hcLen).monotone hk_range.1) hk_lo
      have hhi : t - 1 < zPos cLen (M : ℤ) :=
        lt_of_lt_of_le hk_hi ((zPos_strictMono hcLen).monotone hk_range.2)
      have hpos_le : ∀ a : ℤ, a ≤ (a.natAbs : ℤ) := fun a ↦ Int.le_natAbs
      have hneg_le : ∀ a : ℤ, -(a.natAbs : ℤ) ≤ a := fun a ↦
        neg_le.mp (by rw [← Int.natAbs_neg]; exact Int.le_natAbs)
      have hB1 : ((zPos cLen (M : ℤ)).natAbs : ℤ) ≤ B := by
        exact_mod_cast le_max_left (zPos cLen (M : ℤ)).natAbs (zPos cLen (-(M : ℤ))).natAbs
      have hB2 : ((zPos cLen (-(M : ℤ))).natAbs : ℤ) ≤ B := by
        exact_mod_cast le_max_right (zPos cLen (M : ℤ)).natAbs (zPos cLen (-(M : ℤ))).natAbs
      have ht_lo : -((B : ℤ) + 1) ≤ t := by
        have hneg := hneg_le (zPos cLen (-(M : ℤ)))
        omega
      have ht_hi : t ≤ (B : ℤ) + 1 := by
        have hpos := hpos_le (zPos cLen (M : ℤ))
        omega
      rcases le_abs.mp ht with hpos | hneg <;> omega
    have hk_hi' : t - 1 < zPos cLen k + (cLen k : ℤ) := by
      rwa [← zPos_add_one]
    let iNat : ℕ := (t - 1 - zPos cLen k).toNat
    have hiNat_lt : iNat < cLen k := by omega
    let i : Fin (cLen k) := ⟨iNat, hiNat_lt⟩
    have hxt1 : x (t - 1) = cSeq k i.castSucc := by
      simpa [x, i, iNat] using zChainConcat_apply cLen hcLen cSeq hk_lo hk_hi
    have hxt : x t = cSeq k i.succ := by
      by_cases hilast : iNat + 1 = cLen k
      · have hteq : t = zPos cLen (k + 1) := by
          rw [zPos_add_one]; omega
        have hlt_next : zPos cLen (k + 1) < zPos cLen (k + 1 + 1) :=
          (zPos_strictMono hcLen) (by omega)
        have hxnext := zChainConcat_apply cLen hcLen cSeq (le_of_eq hteq.symm)
          (hteq ▸ hlt_next)
        have h0 : (⟨(t - zPos cLen (k + 1)).toNat, by rw [zPos_add_one] at hlt_next; omega⟩ :
            Fin (cLen (k + 1) + 1)) = 0 := Fin.ext (by simp [hteq])
        change zChainConcat cLen hcLen cSeq t = cSeq k i.succ
        rw [hxnext, h0, hcSeq0, ← hcSeqLast k]
        congr 1
        exact Fin.ext (by simp [i, hilast])
      · have hiNat_lt' : t < zPos cLen (k + 1) := by
          rw [zPos_add_one]; omega
        have hlo' : zPos cLen k ≤ t := by omega
        have hxcurr := zChainConcat_apply cLen hcLen cSeq hlo' hiNat_lt'
        change zChainConcat cLen hcLen cSeq t = cSeq k i.succ
        rw [hxcurr]
        congr 1
        exact Fin.ext (by simp [i, iNat]; omega)
    rw [hxt1, hxt]
    have hdist := hcSeqStep k i
    have h1 : (1 : ℝ) / ((|k| : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
      gcongr; exact_mod_cast hMk
    have h2 : (1 : ℝ) / ((M : ℝ) + 1) < ε := by simpa using hM
    exact lt_trans hdist (lt_of_le_of_lt h1 h2)
  · intro N _
    refine (hy_dense_pos N).mono ?_
    rintro z ⟨k, hkN, rfl⟩
    refine ⟨zPos cLen k, ?_, ?_⟩
    · have hk_nonneg : 0 ≤ k := by omega
      lift k to ℕ using hk_nonneg
      exact le_trans (by exact_mod_cast hkN) (le_zPos_nat hcLen k)
    · have hlt : zPos cLen k < zPos cLen (k + 1) := (zPos_strictMono hcLen) (by omega)
      have h0 := zChainConcat_apply cLen hcLen cSeq le_rfl hlt
      have hfin0 : (⟨(zPos cLen k - zPos cLen k).toNat, by rw [zPos_add_one] at hlt; omega⟩ :
          Fin (cLen k + 1)) = 0 := Fin.ext (by simp)
      change zChainConcat cLen hcLen cSeq (zPos cLen k) = y k
      rw [h0, hfin0, hcSeq0]
  · intro N _
    refine (hy_dense_neg N).mono ?_
    rintro z ⟨k, hkN, rfl⟩
    refine ⟨zPos cLen k, ?_, ?_⟩
    · have hk_nonpos : 0 ≤ -k := by omega
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk_nonpos
      have hk_eq : k = -(m : ℤ) := by omega
      rw [hk_eq]
      exact le_trans (zPos_neg_le hcLen m) (by omega)
    · have hlt : zPos cLen k < zPos cLen (k + 1) := (zPos_strictMono hcLen) (by omega)
      have h0 := zChainConcat_apply cLen hcLen cSeq le_rfl hlt
      have hfin0 : (⟨(zPos cLen k - zPos cLen k).toNat, by rw [zPos_add_one] at hlt; omega⟩ :
          Fin (cLen k + 1)) = 0 := Fin.ext (by simp)
      change zChainConcat cLen hcLen cSeq (zPos cLen k) = y k
      rw [h0, hfin0, hcSeq0]

/-- A system $(X, f)$ admitting a full asymptotic chain is chain transitive. -/
theorem isChainTransitive_of_exists_isFullAsymptoticChain {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] {f : X ≃ₜ X}
    (h : ∃ x : ℤ → X, IsFullAsymptoticChain f x) : IsChainTransitive f := by
  rcases h with ⟨x, hx⟩
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact isChainTransitive_of_isFullAsymptoticChain_metric hx

/-- A dynamical system $(X, f)$ on a nonempty compact metrizable space is chain transitive if and
only if it admits a full asymptotic chain. -/
theorem isChainTransitive_iff_exists_isFullAsymptoticChain {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [Nonempty X] (f : X ≃ₜ X) :
    IsChainTransitive f ↔ ∃ x : ℤ → X, IsFullAsymptoticChain f x := by
  refine ⟨fun hf ↦ ?_, isChainTransitive_of_exists_isFullAsymptoticChain⟩
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact exists_isFullAsymptoticChain_of_isChainTransitive_metric hf

end ChainTransitiveEquiv

section AttachmentSpaceAndHomeo

variable {X : Type*}

/-- The Takens attachment subset
$aX = (X \times \{\infty\}) \cup \{(x_k, k) \mid k \in \mathbb{Z}\}$ inside $X \times \mathbb{Z}^*$.
-/
def attachmentSet (x : ℤ → X) : Set (X × OnePoint ℤ) :=
  (Set.univ ×ˢ {(∞ : OnePoint ℤ)}) ∪ Set.range (fun k : ℤ ↦ (x k, (k : OnePoint ℤ)))

/-- Definitional unfolding of `attachmentSet`. -/
lemma attachmentSet_def (x : ℤ → X) :
    attachmentSet x =
      (Set.univ ×ˢ {(∞ : OnePoint ℤ)}) ∪ Set.range (fun k : ℤ ↦ (x k, (k : OnePoint ℤ))) :=
  rfl

/-- Membership characterization for `attachmentSet`. -/
@[simp, grind =]
lemma mem_attachmentSet_iff {x : ℤ → X} {p : X × OnePoint ℤ} :
    p ∈ attachmentSet x ↔ p.2 = ∞ ∨ ∃ k : ℤ, p = (x k, (k : OnePoint ℤ)) := by
  simp only [attachmentSet, mem_union, mem_prod, mem_univ, mem_singleton_iff, true_and, mem_range,
    eq_comm]

/-- If $(y, k)$ belongs to `attachmentSet x` for $k \in \mathbb{Z}$, then $y = x_k$. -/
lemma eq_of_mem_attachmentSet_coe {x : ℤ → X} {y : X} {k : ℤ}
    (h : (y, (k : OnePoint ℤ)) ∈ attachmentSet x) : y = x k := by
  rcases mem_attachmentSet_iff.mp h with hinf | ⟨m, hm⟩
  · exact False.elim (OnePoint.coe_ne_infty k hinf)
  · have hk : (m : OnePoint ℤ) = (k : OnePoint ℤ) := (Prod.ext_iff.mp hm).2.symm
    have hmk : m = k := OnePoint.coe_injective hk
    subst hmk
    exact (Prod.ext_iff.mp hm).1

/-- In any $T_1$ space $X$, `attachmentSet x` is closed in $X \times \mathbb{Z}^*$. -/
theorem isClosed_attachmentSet [TopologicalSpace X] [T1Space X] (x : ℤ → X) :
    IsClosed (attachmentSet x) := by
  rw [← isOpen_compl_iff]
  have hcompl : (attachmentSet x)ᶜ = ⋃ k : ℤ, ({x k}ᶜ ×ˢ {(k : OnePoint ℤ)}) := by
    ext ⟨y, a⟩
    simp only [mem_compl_iff, mem_attachmentSet_iff, not_or, mem_iUnion, mem_prod,
      mem_singleton_iff]
    induction a using OnePoint.rec with
    | infty =>
      simp only [not_true_eq_false, false_and]
      constructor
      · intro h; exact False.elim h
      · rintro ⟨k, _, h⟩; exact False.elim (OnePoint.infty_ne_coe k h)
    | coe k =>
      simp only [OnePoint.coe_ne_infty, not_false_eq_true, true_and, Prod.mk.injEq,
        OnePoint.coe_eq_coe]
      constructor
      · intro h
        exact ⟨k, fun hy ↦ h ⟨k, hy, rfl⟩, rfl⟩
      · rintro ⟨k', hne, rfl⟩ ⟨m, hmx, rfl⟩
        exact hne hmx
  rw [hcompl]
  refine isOpen_iUnion fun k ↦ (isClosed_singleton.isOpen_compl).prod ?_
  rw [← image_singleton, OnePoint.isOpen_image_coe]
  exact isOpen_discrete _

/-- The Takens attachment space $aX$ associated with a bi-infinite sequence $x : \mathbb{Z} \to X$,
realized as the subtype of `attachmentSet x` in $X \times \mathbb{Z}^*$. -/
abbrev AttachmentSpace (x : ℤ → X) : Type _ :=
  attachmentSet x

instance instCompactSpaceAttachmentSpace [TopologicalSpace X] [CompactSpace X] [T1Space X]
    (x : ℤ → X) : CompactSpace (AttachmentSpace x) :=
  isCompact_iff_compactSpace.mp (isClosed_attachmentSet x).isCompact

instance instMetrizableSpaceAttachmentSpace [TopologicalSpace X] [MetrizableSpace X]
    (x : ℤ → X) : MetrizableSpace (AttachmentSpace x) := by
  let _ : MetricSpace (OnePoint ℤ) := zStarMetricSpace
  infer_instance

instance instCountableAttachmentSpace [Countable X] (x : ℤ → X) :
    Countable (AttachmentSpace x) := by
  let f : AttachmentSpace x → X ⊕ ℤ := fun p ↦
    match p.1.2 with
    | ∞ => Sum.inl p.1.1
    | (k : ℤ) => Sum.inr k
  refine Function.Injective.countable (f := f) fun p q hpq ↦ ?_
  rcases p with ⟨⟨y₁, a₁⟩, ha₁⟩
  rcases q with ⟨⟨y₂, a₂⟩, ha₂⟩
  induction a₁ using OnePoint.rec with
  | infty =>
    induction a₂ using OnePoint.rec with
    | infty =>
      simp only [f, Sum.inl.injEq] at hpq
      exact Subtype.ext (Prod.ext hpq rfl)
    | coe k₂ => simp [f] at hpq
  | coe k₁ =>
    induction a₂ using OnePoint.rec with
    | infty => simp [f] at hpq
    | coe k₂ =>
      simp only [f, Sum.inr.injEq] at hpq
      subst hpq
      have hy₁ : y₁ = x k₁ := eq_of_mem_attachmentSet_coe ha₁
      have hy₂ : y₂ = x k₁ := eq_of_mem_attachmentSet_coe ha₂
      exact Subtype.ext (Prod.ext (hy₁.trans hy₂.symm) rfl)

/-- Canonical embedding $y \mapsto (y, \infty)$ of $X$ into `AttachmentSpace x`. -/
def attachmentEmbed (x : ℤ → X) (y : X) : AttachmentSpace x :=
  ⟨(y, ∞), Or.inl ⟨mem_univ y, mem_singleton ∞⟩⟩

/-- Definitional unfolding of `attachmentEmbed`. -/
lemma attachmentEmbed_def (x : ℤ → X) (y : X) :
    attachmentEmbed x y = ⟨(y, ∞), Or.inl ⟨mem_univ y, mem_singleton ∞⟩⟩ :=
  rfl

/-- Underlying pair of `attachmentEmbed x y`. -/
@[simp, grind =]
lemma coe_attachmentEmbed (x : ℤ → X) (y : X) :
    ((attachmentEmbed x y : AttachmentSpace x) : X × OnePoint ℤ) = (y, ∞) :=
  rfl

/-- Injectivity of `attachmentEmbed x`. -/
theorem attachmentEmbed_injective (x : ℤ → X) : Function.Injective (attachmentEmbed x) := by
  intro y₁ y₂ h
  exact (Prod.ext_iff.mp (congrArg Subtype.val h)).1

/-- Equality characterization for `attachmentEmbed`. -/
@[simp]
lemma attachmentEmbed_inj (x : ℤ → X) {y₁ y₂ : X} :
    attachmentEmbed x y₁ = attachmentEmbed x y₂ ↔ y₁ = y₂ :=
  (attachmentEmbed_injective x).eq_iff

/-- Canonical isolated point $(x_k, k)$ in `AttachmentSpace x` for $k \in \mathbb{Z}$. -/
def attachmentPoint (x : ℤ → X) (k : ℤ) : AttachmentSpace x :=
  ⟨(x k, (k : OnePoint ℤ)), Or.inr ⟨k, rfl⟩⟩

/-- Definitional unfolding of `attachmentPoint`. -/
lemma attachmentPoint_def (x : ℤ → X) (k : ℤ) :
    attachmentPoint x k = ⟨(x k, (k : OnePoint ℤ)), Or.inr ⟨k, rfl⟩⟩ :=
  rfl

/-- Underlying pair of `attachmentPoint x k`. -/
@[simp, grind =]
lemma coe_attachmentPoint (x : ℤ → X) (k : ℤ) :
    ((attachmentPoint x k : AttachmentSpace x) : X × OnePoint ℤ) = (x k, (k : OnePoint ℤ)) :=
  rfl

/-- Injectivity of `attachmentPoint x`. -/
theorem attachmentPoint_injective (x : ℤ → X) : Function.Injective (attachmentPoint x) := by
  intro k₁ k₂ h
  exact OnePoint.coe_injective (Prod.ext_iff.mp (congrArg Subtype.val h)).2

/-- Equality characterization for `attachmentPoint`. -/
@[simp]
lemma attachmentPoint_inj (x : ℤ → X) {k₁ k₂ : ℤ} :
    attachmentPoint x k₁ = attachmentPoint x k₂ ↔ k₁ = k₂ :=
  (attachmentPoint_injective x).eq_iff

/-- Embedded points $(y, \infty)$ are distinct from attached orbit points $(x_k, k)$. -/
@[simp]
lemma attachmentEmbed_ne_attachmentPoint (x : ℤ → X) (y : X) (k : ℤ) :
    attachmentEmbed x y ≠ attachmentPoint x k := by
  intro h
  exact OnePoint.infty_ne_coe k (Prod.ext_iff.mp (congrArg Subtype.val h)).2

/-- Attached orbit points $(x_k, k)$ are distinct from embedded points $(y, \infty)$. -/
@[simp]
lemma attachmentPoint_ne_attachmentEmbed (x : ℤ → X) (k : ℤ) (y : X) :
    attachmentPoint x k ≠ attachmentEmbed x y :=
  (attachmentEmbed_ne_attachmentPoint x y k).symm

/-- Every point of `AttachmentSpace x` is either `attachmentEmbed x y` or `attachmentPoint x k`. -/
theorem attachmentEmbed_or_attachmentPoint {x : ℤ → X} (p : AttachmentSpace x) :
    (∃ y : X, p = attachmentEmbed x y) ∨ (∃ k : ℤ, p = attachmentPoint x k) := by
  rcases p with ⟨⟨y, a⟩, ha⟩
  induction a using OnePoint.rec with
  | infty => exact Or.inl ⟨y, rfl⟩
  | coe k =>
    have hy : y = x k := eq_of_mem_attachmentSet_coe ha
    subst hy
    exact Or.inr ⟨k, rfl⟩

/-- Continuity of `attachmentEmbed x`. -/
theorem continuous_attachmentEmbed [TopologicalSpace X] (x : ℤ → X) :
    Continuous (attachmentEmbed x) :=
  (continuous_id.prodMk continuous_const).subtype_mk _

/-- `attachmentEmbed x` is a closed topological embedding of $X$ into `AttachmentSpace x`. -/
theorem isClosedEmbedding_attachmentEmbed [TopologicalSpace X] (x : ℤ → X) :
    Topology.IsClosedEmbedding (attachmentEmbed x) where
  toIsEmbedding :=
    { toIsInducing := Topology.IsInducing.of_comp (continuous_attachmentEmbed x)
        (continuous_fst.comp continuous_subtype_val) Topology.IsInducing.id
      injective := attachmentEmbed_injective x }
  isClosed_range := by
    have hrange :
        Set.range (attachmentEmbed x) = Subtype.val ⁻¹' (Set.univ ×ˢ {(∞ : OnePoint ℤ)}) := by
      ext p
      rcases attachmentEmbed_or_attachmentPoint p with ⟨y, rfl⟩ | ⟨k, rfl⟩
      · simp
      · simp [OnePoint.coe_ne_infty]
    rw [hrange]
    exact (isClosed_univ.prod OnePoint.isClosed_infty).preimage continuous_subtype_val

/-- `attachmentEmbed x` is a topological embedding. -/
theorem isEmbedding_attachmentEmbed [TopologicalSpace X] (x : ℤ → X) :
    Topology.IsEmbedding (attachmentEmbed x) :=
  (isClosedEmbedding_attachmentEmbed x).toIsEmbedding

/-- The range of `attachmentEmbed x` is closed in `AttachmentSpace x`. -/
theorem isClosed_range_attachmentEmbed [TopologicalSpace X] (x : ℤ → X) :
    IsClosed (Set.range (attachmentEmbed x)) :=
  (isClosedEmbedding_attachmentEmbed x).isClosed_range

/-- Each point `(x k, k)` is isolated in `AttachmentSpace x`. -/
theorem isOpen_singleton_attachmentPoint [TopologicalSpace X] (x : ℤ → X) (k : ℤ) :
    IsOpen ({attachmentPoint x k} : Set (AttachmentSpace x)) := by
  have hpre :
      ({attachmentPoint x k} : Set (AttachmentSpace x)) =
        Subtype.val ⁻¹' (Set.univ ×ˢ {(k : OnePoint ℤ)}) := by
    ext p
    rcases attachmentEmbed_or_attachmentPoint p with ⟨y, rfl⟩ | ⟨m, rfl⟩
    · simp [OnePoint.infty_ne_coe]
    · simp
  rw [hpre]
  refine (isOpen_univ.prod ?_).preimage continuous_subtype_val
  rw [← image_singleton, OnePoint.isOpen_image_coe]
  exact isOpen_discrete _

private def attachmentFun (f : X → X) (x : ℤ → X) (p : AttachmentSpace x) :
    AttachmentSpace x :=
  ⟨(match p.1.2 with
    | ∞ => (f p.1.1, ∞)
    | (k : ℤ) => (x (k + 1), ((k + 1 : ℤ) : OnePoint ℤ))), by
    rcases p with ⟨⟨y, a⟩, ha⟩
    induction a using OnePoint.rec with
    | infty => exact Or.inl ⟨mem_univ _, mem_singleton ∞⟩
    | coe k => exact Or.inr ⟨k + 1, rfl⟩⟩

private def attachmentInvFun [TopologicalSpace X] (f : X ≃ₜ X) (x : ℤ → X)
    (p : AttachmentSpace x) : AttachmentSpace x :=
  ⟨(match p.1.2 with
    | ∞ => (f.symm p.1.1, ∞)
    | (k : ℤ) => (x (k - 1), ((k - 1 : ℤ) : OnePoint ℤ))), by
    rcases p with ⟨⟨y, a⟩, ha⟩
    induction a using OnePoint.rec with
    | infty => exact Or.inl ⟨mem_univ _, mem_singleton ∞⟩
    | coe k => exact Or.inr ⟨k - 1, rfl⟩⟩

private lemma attachmentFun_left_inv [TopologicalSpace X] (f : X ≃ₜ X) (x : ℤ → X)
    (p : AttachmentSpace x) : attachmentInvFun f x (attachmentFun f x p) = p := by
  rcases attachmentEmbed_or_attachmentPoint p with ⟨y, rfl⟩ | ⟨k, rfl⟩
  · apply Subtype.ext
    simp [attachmentFun, attachmentInvFun, f.symm_apply_apply]
  · apply Subtype.ext
    simp [attachmentFun, attachmentInvFun]

private lemma attachmentFun_right_inv [TopologicalSpace X] (f : X ≃ₜ X) (x : ℤ → X)
    (p : AttachmentSpace x) : attachmentFun f x (attachmentInvFun f x p) = p := by
  rcases attachmentEmbed_or_attachmentPoint p with ⟨y, rfl⟩ | ⟨k, rfl⟩
  · apply Subtype.ext
    simp [attachmentFun, attachmentInvFun, f.apply_symm_apply]
  · apply Subtype.ext
    simp [attachmentFun, attachmentInvFun]

private lemma continuous_attachmentFun_metric {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {f : Y → Y} (hf : Continuous f) {x : ℤ → Y} (hx : IsAsymptoticChain f x) :
    Continuous (attachmentFun f x) := by
  rw [continuous_iff_continuousAt]
  intro p
  rcases attachmentEmbed_or_attachmentPoint p with ⟨y, rfl⟩ | ⟨k, rfl⟩
  · rw [ContinuousAt, tendsto_subtype_rng]
    change Tendsto (fun q : AttachmentSpace x ↦ ((attachmentFun f x q).1.1,
      (attachmentFun f x q).1.2)) (𝓝 (attachmentEmbed x y)) (𝓝 (f y, (∞ : OnePoint ℤ)))
    rw [nhds_prod_eq]
    refine Tendsto.prodMk ?_ ?_
    · rw [Metric.tendsto_nhds]
      intro ε hε
      rcases Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (by positivity) with
        ⟨δ, hδpos, hδ⟩
      rcases (isAsymptoticChain_iff_metric f x).mp hx (ε / 2) (by positivity) with ⟨N, hN⟩
      let U₁ : Set Y := Metric.ball y δ
      let U₂ : Set (OnePoint ℤ) :=
        ((↑) '' (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ))ᶜ
      have hU₂o : IsOpen U₂ := by
        rw [OnePoint.isOpen_compl_image_coe]
        exact ⟨isClosed_discrete _, (Finset.finite_toSet _).isCompact⟩
      have hWo : IsOpen (Subtype.val ⁻¹' (U₁ ×ˢ U₂) : Set (AttachmentSpace x)) :=
        (Metric.isOpen_ball.prod hU₂o).preimage continuous_subtype_val
      have hyW : attachmentEmbed x y ∈ Subtype.val ⁻¹' (U₁ ×ˢ U₂) :=
        ⟨Metric.mem_ball_self hδpos, OnePoint.infty_notMem_image_coe⟩
      refine Filter.eventually_of_mem (hWo.mem_nhds hyW) fun q hq ↦ ?_
      rcases attachmentEmbed_or_attachmentPoint q with ⟨z, rfl⟩ | ⟨m, rfl⟩
      · have hz : dist z y < δ := Metric.mem_ball.mp hq.1
        have hfz := hδ hz
        change dist (f z) (f y) < ε
        exact lt_trans hfz (half_lt_self hε)
      · have hxm : dist (x m) y < δ := Metric.mem_ball.mp hq.1
        have hfxm := hδ hxm
        have hm_not : m ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
          intro hmem
          exact hq.2 ⟨m, hmem, rfl⟩
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm_not
        have hm_abs : (N : ℤ) ≤ |m + 1| := by
          rcases hm_not with hlt | hgt
          · exact le_trans (by omega) (neg_le_abs (m + 1))
          · exact le_trans (by omega) (le_abs_self (m + 1))
        have hstep := hN (m + 1) hm_abs
        rw [add_sub_cancel_right] at hstep
        change dist (x (m + 1)) (f y) < ε
        have htri : dist (x (m + 1)) (f y) ≤
            dist (x (m + 1)) (f (x m)) + dist (f (x m)) (f y) :=
          dist_triangle _ _ _
        rw [dist_comm (x (m + 1)) (f (x m))] at htri
        linarith
    · have hsnd : (fun q : AttachmentSpace x ↦ (attachmentFun f x q).1.2) =
          zStarShift ∘ Prod.snd ∘ Subtype.val := by
        ext q
        rcases attachmentEmbed_or_attachmentPoint q with ⟨z, rfl⟩ | ⟨m, rfl⟩ <;> rfl
      rw [hsnd]
      exact (zStarShift.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
  · rw [ContinuousAt, Filter.tendsto_def]
    intro s hs
    have hop := (isOpen_singleton_attachmentPoint x k).mem_nhds (mem_singleton _)
    refine Filter.mem_of_superset hop ?_
    rintro q hq
    rw [mem_singleton_iff.mp hq, mem_preimage]
    exact mem_of_mem_nhds hs

private def zStarNeg : OnePoint ℤ ≃ₜ OnePoint ℤ :=
  Homeomorph.onePointCongr
    { toFun := fun k : ℤ ↦ -k
      invFun := fun k : ℤ ↦ -k
      left_inv := neg_neg
      right_inv := neg_neg
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

private def revAttachment [TopologicalSpace X] (x : ℤ → X) :
    AttachmentSpace x ≃ₜ AttachmentSpace (fun k ↦ x (-k)) where
  toFun p := ⟨(p.1.1, zStarNeg p.1.2), by
    rcases p with ⟨⟨y, a⟩, ha⟩
    induction a using OnePoint.rec with
    | infty => exact Or.inl ⟨mem_univ _, mem_singleton ∞⟩
    | coe k =>
      have hy : y = x k := eq_of_mem_attachmentSet_coe ha
      subst hy
      exact Or.inr ⟨-k, by simp [zStarNeg]⟩⟩
  invFun p := ⟨(p.1.1, zStarNeg p.1.2), by
    rcases p with ⟨⟨y, a⟩, ha⟩
    induction a using OnePoint.rec with
    | infty => exact Or.inl ⟨mem_univ _, mem_singleton ∞⟩
    | coe k =>
      have hy : y = x (-k) := eq_of_mem_attachmentSet_coe (x := fun m ↦ x (-m)) ha
      subst hy
      exact Or.inr ⟨-k, by simp [zStarNeg]⟩⟩
  left_inv p := by
    rcases p with ⟨⟨y, a⟩, ha⟩
    induction a using OnePoint.rec with
    | infty => rfl
    | coe k =>
      apply Subtype.ext
      dsimp only
      refine Prod.ext rfl ?_
      simp [zStarNeg]
  right_inv p := by
    rcases p with ⟨⟨y, a⟩, ha⟩
    induction a using OnePoint.rec with
    | infty => rfl
    | coe k =>
      apply Subtype.ext
      dsimp only
      refine Prod.ext rfl ?_
      simp [zStarNeg]
  continuous_toFun := by
    exact ((continuous_fst.comp continuous_subtype_val).prodMk
      (zStarNeg.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := by
    exact ((continuous_fst.comp continuous_subtype_val).prodMk
      (zStarNeg.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

private lemma attachmentInvFun_eq_conj [TopologicalSpace X] (f : X ≃ₜ X) (x : ℤ → X) :
    attachmentInvFun f x =
      (revAttachment x).symm ∘ attachmentFun f.symm (fun k ↦ x (-k)) ∘ revAttachment x := by
  funext p
  rcases attachmentEmbed_or_attachmentPoint p with ⟨y, rfl⟩ | ⟨k, rfl⟩
  · rfl
  · apply Subtype.ext
    change (x (k - 1), ((k - 1 : ℤ) : OnePoint ℤ)) =
      (x (-(-k + 1)), ((-(-k + 1) : ℤ) : OnePoint ℤ))
    have h1 : k - 1 = -(-k + 1) := by ring
    rw [h1]

/-- The Takens attachment homeomorphism $af : aX \simeqₜ aX$ sending $(y, \infty) \mapsto
(f(y), \infty)$ and $(x_k, k) \mapsto (x_{k+1}, k+1)$ for an asymptotic chain $x$ of
$f : X \simeqₜ X$. -/
def attachmentHomeo [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] (f : X ≃ₜ X)
    {x : ℤ → X} (hx : IsAsymptoticChain f x) : AttachmentSpace x ≃ₜ AttachmentSpace x where
  toFun p :=
    ⟨(match p.1.2 with
      | ∞ => (f p.1.1, ∞)
      | (k : ℤ) => (x (k + 1), ((k + 1 : ℤ) : OnePoint ℤ))), by
      rcases p with ⟨⟨y, a⟩, ha⟩
      induction a using OnePoint.rec with
      | infty => exact Or.inl ⟨mem_univ _, mem_singleton ∞⟩
      | coe k => exact Or.inr ⟨k + 1, rfl⟩⟩
  invFun p :=
    ⟨(match p.1.2 with
      | ∞ => (f.symm p.1.1, ∞)
      | (k : ℤ) => (x (k - 1), ((k - 1 : ℤ) : OnePoint ℤ))), by
      rcases p with ⟨⟨y, a⟩, ha⟩
      induction a using OnePoint.rec with
      | infty => exact Or.inl ⟨mem_univ _, mem_singleton ∞⟩
      | coe k => exact Or.inr ⟨k - 1, rfl⟩⟩
  left_inv p := by exact attachmentFun_left_inv f x p
  right_inv p := by exact attachmentFun_right_inv f x p
  continuous_toFun := by
    let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    change Continuous (attachmentFun f x)
    exact continuous_attachmentFun_metric f.continuous hx
  continuous_invFun := by
    let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    change Continuous (attachmentInvFun f x)
    rw [attachmentInvFun_eq_conj f x]
    exact (revAttachment x).symm.continuous.comp
      ((continuous_attachmentFun_metric f.symm.continuous hx.symm).comp
        (revAttachment x).continuous)

/-- Evaluation of `attachmentHomeo` on `attachmentEmbed x y`. -/
@[simp, grind =]
lemma attachmentHomeo_attachmentEmbed [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    (f : X ≃ₜ X) {x : ℤ → X} (hx : IsAsymptoticChain f x) (y : X) :
    attachmentHomeo f hx (attachmentEmbed x y) = attachmentEmbed x (f y) :=
  rfl

/-- Evaluation of `attachmentHomeo` on `attachmentPoint x k`. -/
@[simp, grind =]
lemma attachmentHomeo_attachmentPoint [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    (f : X ≃ₜ X) {x : ℤ → X} (hx : IsAsymptoticChain f x) (k : ℤ) :
    attachmentHomeo f hx (attachmentPoint x k) = attachmentPoint x (k + 1) :=
  rfl

/-- Evaluation of `(attachmentHomeo f hx).symm` on `attachmentEmbed x y`. -/
@[simp, grind =]
lemma attachmentHomeo_symm_attachmentEmbed [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {x : ℤ → X} (hx : IsAsymptoticChain f x) (y : X) :
    (attachmentHomeo f hx).symm (attachmentEmbed x y) = attachmentEmbed x (f.symm y) :=
  rfl

/-- Evaluation of `(attachmentHomeo f hx).symm` on `attachmentPoint x k`. -/
@[simp, grind =]
lemma attachmentHomeo_symm_attachmentPoint [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {x : ℤ → X} (hx : IsAsymptoticChain f x) (k : ℤ) :
    (attachmentHomeo f hx).symm (attachmentPoint x k) = attachmentPoint x (k - 1) :=
  rfl

/-- Forward iterates of `attachmentHomeo` on `attachmentEmbed x y`. -/
@[simp]
lemma attachmentHomeo_iterate_attachmentEmbed [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {x : ℤ → X} (hx : IsAsymptoticChain f x) (n : ℕ) (y : X) :
    (attachmentHomeo f hx)^[n] (attachmentEmbed x y) = attachmentEmbed x (f^[n] y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      attachmentHomeo_attachmentEmbed, ih]

/-- Forward iterates of `attachmentHomeo` on `attachmentPoint x k`. -/
@[simp]
lemma attachmentHomeo_iterate_attachmentPoint [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {x : ℤ → X} (hx : IsAsymptoticChain f x) (n : ℕ) (k : ℤ) :
    (attachmentHomeo f hx)^[n] (attachmentPoint x k) = attachmentPoint x (k + (n : ℤ)) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, attachmentHomeo_attachmentPoint, ih]
    congr 1; push_cast; ring

/-- Backward iterates of `attachmentHomeo` on `attachmentEmbed x y`. -/
@[simp]
lemma attachmentHomeo_symm_iterate_attachmentEmbed [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {x : ℤ → X} (hx : IsAsymptoticChain f x) (n : ℕ) (y : X) :
    (attachmentHomeo f hx).symm^[n] (attachmentEmbed x y) = attachmentEmbed x (f.symm^[n] y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      attachmentHomeo_symm_attachmentEmbed, ih]

/-- Backward iterates of `attachmentHomeo` on `attachmentPoint x k`. -/
@[simp]
lemma attachmentHomeo_symm_iterate_attachmentPoint [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {x : ℤ → X} (hx : IsAsymptoticChain f x) (n : ℕ) (k : ℤ) :
    (attachmentHomeo f hx).symm^[n] (attachmentPoint x k) = attachmentPoint x (k - (n : ℤ)) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, attachmentHomeo_symm_attachmentPoint, ih]
    congr 1; push_cast; ring

end AttachmentSpaceAndHomeo

section AttachmentProperties

variable {X : Type*}

/-- If $X$ is countable, then `AttachmentSpace x` is countable. -/
theorem countable_attachmentSpace [Countable X] (x : ℤ → X) : Countable (AttachmentSpace x) :=
  inferInstance

/-- Under forward tail density of an asymptotic chain $x$, the $\omega$-limit set of
`attachmentPoint x k` under `attachmentHomeo f hx` equals `Set.range (attachmentEmbed x)`. -/
theorem omegaLimitSet_attachmentHomeo_attachmentPoint_of_dense [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {x : ℤ → X} (hx : IsAsymptoticChain f x)
    (hdense : ∀ N : ℕ, 1 ≤ N → Dense {y : X | ∃ m : ℤ, (N : ℤ) ≤ m ∧ x m = y}) (k : ℤ) :
    omegaLimitSet (attachmentHomeo f hx) (attachmentPoint x k) = Set.range (attachmentEmbed x) := by
  ext p
  constructor
  · intro hp
    rcases attachmentEmbed_or_attachmentPoint p with ⟨y, rfl⟩ | ⟨m, rfl⟩
    · exact mem_range_self y
    · exfalso
      rcases mem_omegaLimitSet_iff_isOpen.mp hp {attachmentPoint x m}
          (isOpen_singleton_attachmentPoint x m) (mem_singleton _) ((m - k).toNat + 1) with
        ⟨n, hn, hfn⟩
      rw [attachmentHomeo_iterate_attachmentPoint, mem_singleton_iff, attachmentPoint_inj] at hfn
      omega
  · rintro ⟨y, rfl⟩
    rw [mem_omegaLimitSet_iff_isOpen]
    intro U hUo hyU N
    rw [isOpen_induced_iff] at hUo
    rcases hUo with ⟨W, hWo, rfl⟩
    have hyW : (y, (∞ : OnePoint ℤ)) ∈ W := hyU
    rcases isOpen_prod_iff.mp hWo y ∞ hyW with ⟨V₁, V₂, hV₁o, hV₂o, hyV₁, hinfV₂, hVW⟩
    have hcomp : IsCompact (((↑) : ℤ → OnePoint ℤ) ⁻¹' V₂)ᶜ :=
      (OnePoint.isOpen_iff_of_mem' hinfV₂).mp hV₂o |>.1
    have hfin : (((↑) : ℤ → OnePoint ℤ) ⁻¹' V₂)ᶜ.Finite := isCompact_iff_finite.mp hcomp
    let M : ℕ := hfin.toFinset.sup Int.natAbs
    let K : ℕ := max (M + 1) (Int.toNat (k + N + 1))
    have hK1 : 1 ≤ K := le_trans (Nat.succ_le_succ (Nat.zero_le M)) (le_max_left _ _)
    rcases (hdense K hK1).exists_mem_open hV₁o ⟨y, hyV₁⟩ with
      ⟨z, ⟨m, hmK, rfl⟩, hxmV₁⟩
    let n : ℕ := (m - k).toNat
    have hnN : N ≤ n := by
      have h1 : Int.toNat (k + N + 1) ≤ K := le_max_right _ _
      omega
    have hm_eq : k + (n : ℤ) = m := by
      have h1 : Int.toNat (k + N + 1) ≤ K := le_max_right _ _
      omega
    have hmV₂ : (m : OnePoint ℤ) ∈ V₂ := by
      by_contra hnot
      have hm_le : m.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.mpr hnot)
      have h1 : M + 1 ≤ K := le_max_left _ _
      have hm_nonneg : 0 ≤ m := by omega
      have hnat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_nonneg
      omega
    refine ⟨n, hnN, ?_⟩
    rw [attachmentHomeo_iterate_attachmentPoint, hm_eq]
    exact hVW (mk_mem_prod hxmV₁ hmV₂)

/-- Under backward tail density of an asymptotic chain $x$, the $\alpha$-limit set of
`attachmentPoint x k` under `attachmentHomeo f hx` equals `Set.range (attachmentEmbed x)`. -/
theorem alphaLimitSet_attachmentHomeo_attachmentPoint_of_dense [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {x : ℤ → X} (hx : IsAsymptoticChain f x)
    (hdense : ∀ N : ℕ, 1 ≤ N → Dense {y : X | ∃ m : ℤ, m ≤ -(N : ℤ) ∧ x m = y}) (k : ℤ) :
    alphaLimitSet (attachmentHomeo f hx) (attachmentPoint x k) = Set.range (attachmentEmbed x) := by
  ext p
  constructor
  · intro hp
    rcases attachmentEmbed_or_attachmentPoint p with ⟨y, rfl⟩ | ⟨m, rfl⟩
    · exact mem_range_self y
    · exfalso
      rcases mem_omegaLimitSet_iff_isOpen.mp hp {attachmentPoint x m}
          (isOpen_singleton_attachmentPoint x m) (mem_singleton _) ((k - m).toNat + 1) with
        ⟨n, hn, hfn⟩
      rw [attachmentHomeo_symm_iterate_attachmentPoint, mem_singleton_iff,
        attachmentPoint_inj] at hfn
      omega
  · rintro ⟨y, rfl⟩
    rw [alphaLimitSet_def, mem_omegaLimitSet_iff_isOpen]
    intro U hUo hyU N
    rw [isOpen_induced_iff] at hUo
    rcases hUo with ⟨W, hWo, rfl⟩
    have hyW : (y, (∞ : OnePoint ℤ)) ∈ W := hyU
    rcases isOpen_prod_iff.mp hWo y ∞ hyW with ⟨V₁, V₂, hV₁o, hV₂o, hyV₁, hinfV₂, hVW⟩
    have hcomp : IsCompact (((↑) : ℤ → OnePoint ℤ) ⁻¹' V₂)ᶜ :=
      (OnePoint.isOpen_iff_of_mem' hinfV₂).mp hV₂o |>.1
    have hfin : (((↑) : ℤ → OnePoint ℤ) ⁻¹' V₂)ᶜ.Finite := isCompact_iff_finite.mp hcomp
    let M : ℕ := hfin.toFinset.sup Int.natAbs
    let K : ℕ := max (M + 1) (Int.toNat (N - k + 1))
    have hK1 : 1 ≤ K := le_trans (Nat.succ_le_succ (Nat.zero_le M)) (le_max_left _ _)
    rcases (hdense K hK1).exists_mem_open hV₁o ⟨y, hyV₁⟩ with
      ⟨z, ⟨m, hmK, rfl⟩, hxmV₁⟩
    let n : ℕ := (k - m).toNat
    have hnN : N ≤ n := by
      have h1 : Int.toNat (N - k + 1) ≤ K := le_max_right _ _
      omega
    have hm_eq : k - (n : ℤ) = m := by
      have h1 : Int.toNat (N - k + 1) ≤ K := le_max_right _ _
      omega
    have hmV₂ : (m : OnePoint ℤ) ∈ V₂ := by
      by_contra hnot
      have hm_le : m.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.mpr hnot)
      have h1 : M + 1 ≤ K := le_max_left _ _
      have hm_nonpos : m ≤ 0 := by omega
      have hnat : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hm_nonpos
      omega
    refine ⟨n, hnN, ?_⟩
    change (attachmentHomeo f hx).symm^[n] (attachmentPoint x k) ∈ Subtype.val ⁻¹' W
    rw [attachmentHomeo_symm_iterate_attachmentPoint, hm_eq]
    exact hVW (mk_mem_prod hxmV₁ hmV₂)

/-- For a full asymptotic chain $x$, the $\omega$-limit set of `(x k, k)` under
`attachmentHomeo f hx.1` equals `Set.range (attachmentEmbed x)`. -/
theorem omegaLimitSet_attachmentHomeo_attachmentPoint [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {x : ℤ → X} (hx : IsFullAsymptoticChain f x) (k : ℤ) :
    omegaLimitSet (attachmentHomeo f hx.1) (attachmentPoint x k) =
      Set.range (attachmentEmbed x) :=
  omegaLimitSet_attachmentHomeo_attachmentPoint_of_dense f hx.1 hx.2.1 k

/-- For a full asymptotic chain $x$, the $\alpha$-limit set of `(x k, k)` under
`attachmentHomeo f hx.1` equals `Set.range (attachmentEmbed x)`. -/
theorem alphaLimitSet_attachmentHomeo_attachmentPoint [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {x : ℤ → X} (hx : IsFullAsymptoticChain f x) (k : ℤ) :
    alphaLimitSet (attachmentHomeo f hx.1) (attachmentPoint x k) =
      Set.range (attachmentEmbed x) :=
  alphaLimitSet_attachmentHomeo_attachmentPoint_of_dense f hx.1 hx.2.2 k

/-- Any topological semiconjugacy $\varphi : X \to Y$ with $\varphi \circ f = g \circ \varphi$
preserves the Conley chain relation `ChainReaches`. -/
theorem chainReaches_map_of_semiconj {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → X} {g : Y → Y} {φ : X → Y} (hφ : Continuous φ)
    (hconj : ∀ x : X, φ (f x) = g (φ x)) {x₁ x₂ : X} (h : ChainReaches f x₁ x₂) :
    ChainReaches g (φ x₁) (φ x₂) := by
  intro E hE
  let ψ : X × X → Y × Y := fun p ↦ (φ p.1, φ p.2)
  have hψ : Continuous ψ := (hφ.comp continuous_fst).prodMk (hφ.comp continuous_snd)
  have hF : ψ ⁻¹' E ∈ 𝓝ˢ (Set.diagonal X) := by
    rcases mem_nhdsSet_iff_exists.mp hE with ⟨U, hUo, hdiagU, hUE⟩
    refine mem_nhdsSet_iff_exists.mpr ⟨ψ ⁻¹' U, hUo.preimage hψ, fun p hp ↦ ?_,
      preimage_mono hUE⟩
    rcases p with ⟨a, b⟩
    simp only [Set.mem_diagonal_iff] at hp
    subst hp
    exact hdiagU (Set.mem_diagonal _)
  rcases h (ψ ⁻¹' E) hF with ⟨n, hn, s, hs0, hsn, hsstep⟩
  refine ⟨n, hn, fun j ↦ φ (s j), by dsimp only; rw [hs0], by dsimp only; rw [hsn], fun i ↦ ?_⟩
  have hstep := hsstep i
  simp only [mem_preimage, ψ, hconj] at hstep
  exact hstep

/-- If $(X, f)$ is chain transitive and $x$ is a full asymptotic chain for $f$, then the
attachment system `(AttachmentSpace x, attachmentHomeo f hx.1)` is chain transitive. -/
theorem isChainTransitive_attachmentHomeo [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    {f : X ≃ₜ X} (hf : IsChainTransitive f) {x : ℤ → X} (hx : IsFullAsymptoticChain f x) :
    IsChainTransitive (attachmentHomeo f hx.1) := by
  let g := attachmentHomeo f hx.1
  let e : AttachmentSpace x := attachmentEmbed x (x 0)
  refine isChainTransitive_of_exists_base ⟨e, fun p ↦ ?_⟩
  have he_omega : ∀ k : ℤ, e ∈ omegaLimitSet g (attachmentPoint x k) := fun k ↦ by
    rw [omegaLimitSet_attachmentHomeo_attachmentPoint f hx k]
    exact mem_range_self (x 0)
  have he_alpha : ∀ k : ℤ, e ∈ alphaLimitSet g (attachmentPoint x k) := fun k ↦ by
    rw [alphaLimitSet_attachmentHomeo_attachmentPoint f hx k]
    exact mem_range_self (x 0)
  rcases attachmentEmbed_or_attachmentPoint p with ⟨y, rfl⟩ | ⟨k, rfl⟩
  · constructor
    · exact chainReaches_map_of_semiconj (continuous_attachmentEmbed x)
        (fun z ↦ (attachmentHomeo_attachmentEmbed f hx.1 z).symm) (hf y (x 0))
    · exact chainReaches_map_of_semiconj (continuous_attachmentEmbed x)
        (fun z ↦ (attachmentHomeo_attachmentEmbed f hx.1 z).symm) (hf (x 0) y)
  · constructor
    · exact wandersTo_subset_chainReaches g.continuous (attachmentPoint x k)
        (omegaLimitSet_subset_wandersTo g (attachmentPoint x k) (he_omega k))
    · exact (chainReaches_symm_iff g e (attachmentPoint x k)).mpr
        (wandersTo_subset_chainReaches g.symm.continuous (attachmentPoint x k)
          (omegaLimitSet_subset_wandersTo g.symm (attachmentPoint x k) (he_alpha k)))

/-- For a full asymptotic chain $x$, the set of isolated points of `AttachmentSpace x` equals
`Set.range (attachmentPoint x)`. -/
theorem isolatedPts_attachmentSpace_eq [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    (f : X ≃ₜ X) {x : ℤ → X} (hx : IsFullAsymptoticChain f x) :
    {p : AttachmentSpace x | IsOpen ({p} : Set (AttachmentSpace x))} =
      Set.range (attachmentPoint x) := by
  ext p
  rcases attachmentEmbed_or_attachmentPoint p with ⟨y, rfl⟩ | ⟨k, rfl⟩
  · constructor
    · intro hopen
      have hy : attachmentEmbed x y ∈
          omegaLimitSet (attachmentHomeo f hx.1) (attachmentPoint x 0) := by
        rw [omegaLimitSet_attachmentHomeo_attachmentPoint f hx 0]
        exact mem_range_self y
      rcases mem_omegaLimitSet_iff_isOpen.mp hy {attachmentEmbed x y} hopen (mem_singleton _) 1 with
        ⟨n, _, hfn⟩
      rw [attachmentHomeo_iterate_attachmentPoint, mem_singleton_iff] at hfn
      exact False.elim (attachmentPoint_ne_attachmentEmbed x (0 + n) y hfn)
    · rintro ⟨k, hk⟩
      exact False.elim (attachmentPoint_ne_attachmentEmbed x k y hk)
  · exact ⟨fun _ ↦ mem_range_self k, fun _ ↦ isOpen_singleton_attachmentPoint x k⟩

/-- For a full asymptotic chain $x$, the nonwandering set of `attachmentHomeo f hx.1` equals
`Set.range (attachmentEmbed x)`. -/
theorem nonwanderingSet_attachmentHomeo_eq [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    (f : X ≃ₜ X) {x : ℤ → X} (hx : IsFullAsymptoticChain f x) :
    Dynamics.nonwanderingSet (attachmentHomeo f hx.1) = Set.range (attachmentEmbed x) := by
  ext p
  rcases attachmentEmbed_or_attachmentPoint p with ⟨y, rfl⟩ | ⟨k, rfl⟩
  · constructor
    · intro _; exact mem_range_self y
    · intro _
      have hsub : omegaLimitSet (attachmentHomeo f hx.1) (attachmentPoint x 0) ⊆
          Dynamics.nonwanderingSet (attachmentHomeo f hx.1) :=
        omegaLimitSet_subset_nonwanderingSet (attachmentHomeo f hx.1) (attachmentPoint x 0)
      refine hsub ?_
      rw [omegaLimitSet_attachmentHomeo_attachmentPoint f hx 0]
      exact mem_range_self y
  · constructor
    · intro hnw
      have hper : attachmentPoint x k ∈ Function.periodicPts (attachmentHomeo f hx.1) :=
        (mem_nonwanderingSet_iff_isPeriodicPt_of_isolated
          (isOpen_singleton_attachmentPoint x k)).mp hnw
      rcases hper with ⟨n, hn1, hfn⟩
      change (attachmentHomeo f hx.1)^[n] (attachmentPoint x k) = attachmentPoint x k at hfn
      rw [attachmentHomeo_iterate_attachmentPoint, attachmentPoint_inj] at hfn
      omega
    · rintro ⟨y, hy⟩
      exact False.elim (attachmentEmbed_ne_attachmentPoint x y k hy)

end AttachmentProperties

section BowenSharkovsky

/-- Topological conjugacy preserves chain transitivity. -/
theorem isChainTransitive_of_homeomorph_conj {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X ≃ₜ X} {g : Y ≃ₜ Y} (e : X ≃ₜ Y)
    (he : ∀ x : X, e (f x) = g (e x)) (hg : IsChainTransitive g) :
    IsChainTransitive f := by
  have he_symm : ∀ y : Y, e.symm (g y) = f (e.symm y) := by
    intro y
    have h := congrArg e.symm (he (e.symm y))
    simpa only [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply] using h.symm
  intro x₁ x₂
  simpa only [Homeomorph.symm_apply_apply] using
    chainReaches_map_of_semiconj e.symm.continuous he_symm (hg (e x₁) (e x₂))

/-- A dynamical system $(X, f)$ on a nonempty compact metrizable space is chain transitive if and
only if it is topologically conjugate to the restriction of some dynamical system $(Y, g)$ to the
$\omega$-limit set of a point $y \in Y$. -/
theorem isChainTransitive_iff_iso_omegaLimitSet {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [Nonempty X] (f : X ≃ₜ X) :
    IsChainTransitive f ↔
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
        (g : Y ≃ₜ Y) (y : Y) (e : X ≃ₜ omegaLimitSet g y), ∀ x, (e (f x) : Y) = g (e x) := by
  constructor
  · intro hf
    rcases (isChainTransitive_iff_exists_isFullAsymptoticChain f).mp hf with ⟨x, hx⟩
    let g := attachmentHomeo f hx.1
    let y : AttachmentSpace x := attachmentPoint x 0
    have homega : omegaLimitSet g y = Set.range (attachmentEmbed x) :=
      omegaLimitSet_attachmentHomeo_attachmentPoint f hx 0
    let e : X ≃ₜ omegaLimitSet g y :=
      { toFun := fun z ↦ ⟨attachmentEmbed x z, homega ▸ mem_range_self z⟩
        invFun := fun p ↦ p.1.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ by
          have hp : p.1 ∈ Set.range (attachmentEmbed x) := homega ▸ p.2
          rcases hp with ⟨z, hz⟩
          apply Subtype.ext
          dsimp only
          rw [← hz]
          rfl
        continuous_toFun := (continuous_attachmentEmbed x).subtype_mk _
        continuous_invFun :=
          continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val) }
    refine ⟨AttachmentSpace x, inferInstance, inferInstance, inferInstance, g, y, e, ?_⟩
    intro z
    exact (attachmentHomeo_attachmentEmbed f hx.1 z).symm
  · rintro ⟨Y, _, _, _, g, y, e, hconj⟩
    rcases isChainTransitiveSubset_omegaLimitSet g y with ⟨hinv, hg_trans⟩
    refine isChainTransitive_of_homeomorph_conj e (fun z ↦ ?_) hg_trans
    apply Subtype.ext
    exact hconj z

end BowenSharkovsky

end Papers.arxiv_2606_01499
