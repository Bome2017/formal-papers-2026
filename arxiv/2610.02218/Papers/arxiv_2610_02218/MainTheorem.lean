module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hu Tan, Ying Zhang, "Fuglede's Conjecture
   for Cyclic Groups of Square-free Order", arXiv:2610.02218, https://arxiv.org/abs/2610.02218.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2610_02218.SpectralTransversal
public import Papers.arxiv_2610_02218.TilingSpectrum

/-!
# Fuglede's Conjecture for Cyclic Groups of Square-Free Order

This module proves Fuglede's spectral-set conjecture for cyclic groups $\mathbb{Z}/N\mathbb{Z}$ of
arbitrary square-free order $N \ge 1$ under standard Lean axioms, combining the spectral
transversal theorem (`(1) => (3)`) from `SpectralTransversal` with Tijdeman's finite-dilation
transversal theorem (`(2) => (3)`) and the explicit subgroup tiling and canonical spectrum
constructions (`(3) => (1) & (2)`) from `TilingSpectrum`. It also bridges the cyclic equivalence to
general finite-abelian spectrality, $\ell^2(A)$ orthogonal character bases, and group tilings, and
verifies both positive and negative intended-domain benchmark examples on $\mathbb{Z}/6\mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2610_02218.IsAbelianSpectral.nonempty`,
  `Papers.arxiv_2610_02218.IsCyclicSpectral.nonempty`,
  `Papers.arxiv_2610_02218.TilesGroup.nonempty`,
  `Papers.arxiv_2610_02218.TilesCyclic.nonempty`,
  `Papers.arxiv_2610_02218.not_isCyclicSpectral_empty`,
  `Papers.arxiv_2610_02218.not_tilesCyclic_empty`,
  `Papers.arxiv_2610_02218.card_dvd_of_tilesCyclic`: nonemptiness of spectral sets and group
  tiles, exclusion of the empty set, and divisibility $|A| \mid N$ for cyclic tiles.
* `Papers.arxiv_2610_02218.isCyclicSpectral_iff_exists_dvd_bijOn_castHom`,
  `Papers.arxiv_2610_02218.isCyclicSpectral_iff_tilesCyclic`,
  `Papers.arxiv_2610_02218.isAbelianSpectral_iff_tilesGroup_zmod`,
  `Papers.arxiv_2610_02218.exists_orthogonalBasis_l2_iff_tilesGroup_zmod`,
  `Papers.arxiv_2610_02218.squarefree_cyclic_fuglede_tfae`: equivalence of spectrality,
  translational tiling, and complete residue representation modulo $m = |A|$ on
  $\mathbb{Z}/N\mathbb{Z}$ for square-free $N \ge 1$.
* `Papers.arxiv_2610_02218.squarefree_cyclic_fuglede`,
  `Papers.arxiv_2610_02218.image_div_eq_subgroupMultiples_of_isCyclicSpectral`,
  `Papers.arxiv_2610_02218.isTiling_subgroupMultiples_and_isCyclicSpectralPair_of_tilesCyclic`,
`Papers.arxiv_2610_02218.isTiling_subgroupMultiples_and_isCyclicSpectralPair_of_isCyclicSpectral`
  — explicit canonical subgroup tiling $A \oplus m\mathbb{Z}_N = \mathbb{Z}_N$, canonical spectrum
  $(N / m)\{0, 1, \dots, m - 1\}$, $(N / m)$-dilation identity, and full main theorem package.
* `Papers.arxiv_2610_02218.isCyclicSpectral_zmod_six_transversal`,
  `Papers.arxiv_2610_02218.tilesCyclic_zmod_six_transversal`,
  `Papers.arxiv_2610_02218.isTiling_subgroupMultiples_zmod_six_transversal`,
  `Papers.arxiv_2610_02218.isCyclicSpectralPair_standardCyclicSpectrum_zmod_six_transversal`,
  `Papers.arxiv_2610_02218.isAbelianSpectral_and_tilesGroup_zmod_six_transversal`,
  `Papers.arxiv_2610_02218.exists_non_subgroup_spectral_tile_zmod_six`,
  `Papers.arxiv_2610_02218.not_isCyclicSpectral_zmod_six_collision`,
  `Papers.arxiv_2610_02218.not_tilesCyclic_zmod_six_collision`,
  `Papers.arxiv_2610_02218.not_isAbelianSpectral_and_not_tilesGroup_zmod_six_collision`,
  `Papers.arxiv_2610_02218.not_isCyclicSpectral_zmod_six_card_four`,
  `Papers.arxiv_2610_02218.not_tilesCyclic_zmod_six_card_four`,
  `Papers.arxiv_2610_02218.not_isAbelianSpectral_and_not_tilesGroup_zmod_six_card_four`:
  positive non-subgroup transversal witness $\{0, 1, 5\}$ and negative non-transversal $\{0, 1, 3\}$
  and non-divisor $\{0, 1, 2, 3\}$ benchmark checks in $\mathbb{Z}/6\mathbb{Z}$.

## Source correspondence

* `Squarefree_Cyclic_Fuglede_for_Advances_2026-09-10.tex`:
  * Section 1.3 (`\label{thm:main}`, lines 230–245) and Section 3 (`\label{sec:mainproof}`,
    lines 564–595):
    `Papers.arxiv_2610_02218.isCyclicSpectral_iff_exists_dvd_bijOn_castHom`,
    `Papers.arxiv_2610_02218.isCyclicSpectral_iff_tilesCyclic`,
    `Papers.arxiv_2610_02218.isAbelianSpectral_iff_tilesGroup_zmod`,
    `Papers.arxiv_2610_02218.squarefree_cyclic_fuglede_tfae`,
    `Papers.arxiv_2610_02218.squarefree_cyclic_fuglede`,
  `Papers.arxiv_2610_02218.isTiling_subgroupMultiples_and_isCyclicSpectralPair_of_tilesCyclic`,
`Papers.arxiv_2610_02218.isTiling_subgroupMultiples_and_isCyclicSpectralPair_of_isCyclicSpectral`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_02218

/-! ### 1. Nonemptiness, empty-set exclusion, and tile cardinality divisibility -/

section Preliminaries

/-- Every spectral subset of an additive commutative group is nonempty. -/
theorem IsAbelianSpectral.nonempty {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    (h : IsAbelianSpectral A) : A.Nonempty := by
  obtain ⟨Λ, hΛ⟩ := isAbelianSpectral_iff.mp h
  rw [isAbelianSpectralPair_def] at hΛ
  exact hΛ.1

/-- Every cyclic spectral subset of $\mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$) is nonempty. -/
theorem IsCyclicSpectral.nonempty {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (h : IsCyclicSpectral A) : A.Nonempty := by
  obtain ⟨Λ, hΛ⟩ := isCyclicSpectral_iff.mp h
  rw [isCyclicSpectralPair_def] at hΛ
  exact hΛ.1

/-- Every finite subset $A$ that tiles an additive commutative group $G$ is nonempty. -/
theorem TilesGroup.nonempty {G : Type*} [AddCommGroup G] {A : Finset G}
    (h : TilesGroup A) : A.Nonempty := by
  obtain ⟨B, hAB⟩ := tilesGroup_iff.mp h
  obtain ⟨⟨⟨a, ha⟩, _⟩, _⟩ := (isGroupTiling_iff_bijective.mp hAB).surjective 0
  exact ⟨a, ha⟩

/-- Every finite subset $A$ that tiles $\mathbb{Z}/N\mathbb{Z}$ is nonempty. -/
theorem TilesCyclic.nonempty {N : ℕ} {A : Finset (ZMod N)} (h : TilesCyclic A) : A.Nonempty :=
  (tilesCyclic_iff_tilesGroup.mp h).nonempty

/-- The empty subset of $\mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$) is not cyclic spectral. -/
theorem not_isCyclicSpectral_empty (N : ℕ) [NeZero N] :
    ¬ IsCyclicSpectral (∅ : Finset (ZMod N)) := fun h ↦ by
  obtain ⟨x, hx⟩ := h.nonempty
  exact Finset.notMem_empty x hx

/-- The empty subset of $\mathbb{Z}/N\mathbb{Z}$ does not tile $\mathbb{Z}/N\mathbb{Z}$. -/
theorem not_tilesCyclic_empty (N : ℕ) : ¬ TilesCyclic (∅ : Finset (ZMod N)) := fun h ↦ by
  obtain ⟨x, hx⟩ := h.nonempty
  exact Finset.notMem_empty x hx

/-- If $A \subseteq \mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$) tiles $\mathbb{Z}/N\mathbb{Z}$, then
$|A|$ divides $N$. -/
theorem card_dvd_of_tilesCyclic {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (htil : TilesCyclic A) : A.card ∣ N := by
  obtain ⟨B, hAB⟩ := tilesCyclic_iff.mp htil
  exact ⟨B.card, hAB.card_mul_card.symm⟩

end Preliminaries

/-! ### 2. Main equivalences and canonical complement/spectrum structure -/

section MainTheorem

/-- For square-free $N \ne 0$ and a finite subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ of
cardinality $m$, $A$ is cyclic spectral in $\mathbb{Z}/N\mathbb{Z}$ if and only if $m \mid N$ and
reduction modulo $m$ maps $A$ bijectively onto $\mathbb{Z}/m\mathbb{Z}$. -/
theorem isCyclicSpectral_iff_exists_dvd_bijOn_castHom {N m : ℕ} [NeZero N] (hsq : Squarefree N)
    {A : Finset (ZMod N)} (hm : A.card = m) :
    IsCyclicSpectral A ↔
      ∃ hdiv : m ∣ N, Set.BijOn (ZMod.castHom hdiv (ZMod m)) (A : Set (ZMod N)) Set.univ :=
  ⟨spectral_imp_dvd_and_bijOn_castHom hsq hm,
    fun ⟨hdiv, hbij⟩ ↦ isCyclicSpectral_of_bijOn_castHom hm hdiv hbij⟩

/-- Fuglede's conjecture for cyclic groups of square-free order $N \ne 0$: a finite subset
$A \subseteq \mathbb{Z}/N\mathbb{Z}$ is cyclic spectral if and only if $A$ tiles
$\mathbb{Z}/N\mathbb{Z}$. -/
theorem isCyclicSpectral_iff_tilesCyclic {N : ℕ} [NeZero N] (hsq : Squarefree N)
    (A : Finset (ZMod N)) :
    IsCyclicSpectral A ↔ TilesCyclic A :=
  (isCyclicSpectral_iff_exists_dvd_bijOn_castHom hsq rfl).trans
    (tilesCyclic_iff_exists_dvd_bijOn_castHom hsq rfl).symm

/-- Fuglede's conjecture for $\mathbb{Z}/N\mathbb{Z}$ of square-free order $N \ne 0$ in the general
finite-abelian formulation: a finite subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ is spectral via
additive characters `AddChar (ZMod N) ℂ` if and only if $A$ tiles $\mathbb{Z}/N\mathbb{Z}$ in the
sense of `AddSubgroup.IsComplement`. -/
theorem isAbelianSpectral_iff_tilesGroup_zmod {N : ℕ} [NeZero N] (hsq : Squarefree N)
    (A : Finset (ZMod N)) :
    IsAbelianSpectral A ↔ TilesGroup A := by
  rw [← isCyclicSpectral_iff_isAbelianSpectral, ← tilesCyclic_iff_tilesGroup]
  exact isCyclicSpectral_iff_tilesCyclic hsq A

/-- Hilbert-space $\ell^2(A)$ formulation of Fuglede's conjecture on $\mathbb{Z}/N\mathbb{Z}$ for
square-free $N \ne 0$: $A$ is nonempty and admits a finite set $\Lambda$ of additive characters
whose restrictions form a pairwise orthogonal $\mathbb{C}$-basis of
$\ell^2(A) = \mathrm{EuclideanSpace}\ \mathbb{C}\ A$ if and only if $A$ tiles
$\mathbb{Z}/N\mathbb{Z}$. -/
theorem exists_orthogonalBasis_l2_iff_tilesGroup_zmod {N : ℕ} [NeZero N] (hsq : Squarefree N)
    (A : Finset (ZMod N)) :
    (∃ Λ : Finset (AddChar (ZMod N) ℂ), A.Nonempty ∧
      ∃ b : Module.Basis Λ ℂ (EuclideanSpace ℂ A),
        (∀ χ : Λ, b χ = abelianCharRestrictL2 A χ.1) ∧
          Pairwise (fun χ₁ χ₂ : Λ ↦ inner ℂ (b χ₁) (b χ₂) = 0)) ↔
      TilesGroup A :=
  isAbelianSpectral_iff_exists_orthogonalBasis_l2.symm.trans
    (isAbelianSpectral_iff_tilesGroup_zmod hsq A)

/-- Three-way `List.TFAE` equivalence for a finite subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ of
cardinality $m$ in a cyclic group of square-free order $N \ne 0$:
(1) $A$ is cyclic spectral in $\mathbb{Z}/N\mathbb{Z}$;
(2) $A$ tiles $\mathbb{Z}/N\mathbb{Z}$;
(3) $m \mid N$ and reduction modulo $m$ maps $A$ bijectively onto $\mathbb{Z}/m\mathbb{Z}$. -/
theorem squarefree_cyclic_fuglede_tfae {N m : ℕ} [NeZero N] (hsq : Squarefree N)
    {A : Finset (ZMod N)} (hm : A.card = m) :
    List.TFAE
      [IsCyclicSpectral A,
       TilesCyclic A,
       ∃ hdiv : m ∣ N, Set.BijOn (ZMod.castHom hdiv (ZMod m)) (A : Set (ZMod N)) Set.univ] := by
  refine List.tfae_of_forall
    (b := ∃ hdiv : m ∣ N, Set.BijOn (ZMod.castHom hdiv (ZMod m)) (A : Set (ZMod N)) Set.univ) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact isCyclicSpectral_iff_exists_dvd_bijOn_castHom hsq hm
  · exact tilesCyclic_iff_exists_dvd_bijOn_castHom hsq hm
  · exact Iff.rfl

/-- If $N \ne 0$ is square-free and $A \subseteq \mathbb{Z}/N\mathbb{Z}$ of cardinality $m$ is
cyclic spectral, then $A \oplus m\mathbb{Z}_N = \mathbb{Z}_N$ (`subgroupMultiples N m`) and
$(N / m)\{0, 1, \dots, m - 1\}$ (`standardCyclicSpectrum N m`) is a cyclic spectrum of $A$. -/
theorem isTiling_subgroupMultiples_and_isCyclicSpectralPair_of_isCyclicSpectral {N m : ℕ}
    [NeZero N] (hsq : Squarefree N) {A : Finset (ZMod N)} (hm : A.card = m)
    (hspec : IsCyclicSpectral A) :
    ZMod.IsTiling A (subgroupMultiples N m) ∧
      IsCyclicSpectralPair A (standardCyclicSpectrum N m) := by
  obtain ⟨hdiv, hbij⟩ := spectral_imp_dvd_and_bijOn_castHom hsq hm hspec
  exact ⟨isTiling_subgroupMultiples_of_bijOn_castHom hm hdiv hbij,
    isCyclicSpectralPair_standardCyclicSpectrum_of_bijOn_castHom hm hdiv hbij⟩

/-- If $N \ne 0$ is square-free and $A \subseteq \mathbb{Z}/N\mathbb{Z}$ of cardinality $m$ tiles
$\mathbb{Z}/N\mathbb{Z}$, then $A \oplus m\mathbb{Z}_N = \mathbb{Z}_N$ (`subgroupMultiples N m`) and
$(N / m)\{0, 1, \dots, m - 1\}$ (`standardCyclicSpectrum N m`) is a cyclic spectrum of $A$. -/
theorem isTiling_subgroupMultiples_and_isCyclicSpectralPair_of_tilesCyclic {N m : ℕ}
    [NeZero N] (hsq : Squarefree N) {A : Finset (ZMod N)} (hm : A.card = m)
    (htil : TilesCyclic A) :
    ZMod.IsTiling A (subgroupMultiples N m) ∧
      IsCyclicSpectralPair A (standardCyclicSpectrum N m) := by
  obtain ⟨hdiv, hbij⟩ := dvd_and_bijOn_castHom_of_tilesCyclic hsq hm htil
  exact ⟨isTiling_subgroupMultiples_of_bijOn_castHom hm hdiv hbij,
    isCyclicSpectralPair_standardCyclicSpectrum_of_bijOn_castHom hm hdiv hbij⟩

/-- If $N \ne 0$ is square-free and $A \subseteq \mathbb{Z}/N\mathbb{Z}$ of cardinality $m$ is
cyclic spectral, then dilation by $N / m$ maps $A$ onto the subgroup $(N / m)\mathbb{Z}_N$
(`subgroupMultiples N (N / m)`). -/
theorem image_div_eq_subgroupMultiples_of_isCyclicSpectral {N m : ℕ} [NeZero N]
    (hsq : Squarefree N) {A : Finset (ZMod N)} (hm : A.card = m) (hspec : IsCyclicSpectral A) :
    A.image (fun a : ZMod N ↦ ((N / m : ℕ) : ZMod N) * a) = subgroupMultiples N (N / m) :=
  image_div_eq_subgroupMultiples_of_tilesCyclic hsq hm
    ((isCyclicSpectral_iff_tilesCyclic hsq A).mp hspec)
    (hm ▸ card_dvd_of_isCyclicSpectral hsq hspec)

/-- Complete main theorem for cyclic groups of square-free order $N \ne 0$: for any finite subset
$A \subseteq \mathbb{Z}/N\mathbb{Z}$ of cardinality $m$, cyclic spectrality of $A$, translational
tiling by $A$, and bijectivity of reduction modulo $m$ onto $\mathbb{Z}/m\mathbb{Z}$ (with
$m \mid N$) are pairwise equivalent, and whenever they hold, $A$ tiles $\mathbb{Z}/N\mathbb{Z}$
with subgroup complement $m\mathbb{Z}_N$ and admits the canonical spectrum
$(N / m)\{0, 1, \dots, m - 1\}$. -/
theorem squarefree_cyclic_fuglede {N m : ℕ} [NeZero N] (hsq : Squarefree N)
    {A : Finset (ZMod N)} (hm : A.card = m) :
    (IsCyclicSpectral A ↔ TilesCyclic A) ∧
      (TilesCyclic A ↔
        ∃ hdiv : m ∣ N, Set.BijOn (ZMod.castHom hdiv (ZMod m)) (A : Set (ZMod N)) Set.univ) ∧
      (IsCyclicSpectral A →
        ZMod.IsTiling A (subgroupMultiples N m) ∧
          IsCyclicSpectralPair A (standardCyclicSpectrum N m)) :=
  ⟨isCyclicSpectral_iff_tilesCyclic hsq A,
    tilesCyclic_iff_exists_dvd_bijOn_castHom hsq hm,
    isTiling_subgroupMultiples_and_isCyclicSpectralPair_of_isCyclicSpectral hsq hm⟩

end MainTheorem

/-! ### 3. Positive and negative intended-domain benchmark checks on $\mathbb{Z}/6\mathbb{Z}$ -/

section ZModSixBenchmarks

private lemma squarefree_six : Squarefree 6 := by
  intro x hx
  have hle : x ≤ 6 := Nat.le_of_dvd (by decide) ((dvd_mul_right x x).trans hx)
  have hdec : ∀ q ∈ Finset.range 7, q * q ∣ 6 → q = 1 := by decide
  rw [hdec x (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hx]
  exact isUnit_one

private lemma bijOn_castHom_zmod_six_transversal :
    Set.BijOn (ZMod.castHom (⟨2, rfl⟩ : 3 ∣ 6) (ZMod 3))
      (({0, 1, 5} : Finset (ZMod 6)) : Set (ZMod 6)) Set.univ := by
  have hm : ({0, 1, 5} : Finset (ZMod 6)).card = 3 := by decide
  have hdiv : 3 ∣ 6 := ⟨2, rfl⟩
  refine bijOn_castHom_of_injOn_of_card_eq hm hdiv ?_
  intro x hx y hy hxy
  rw [← ZMod.natCast_val_eq_castHom hdiv, ← ZMod.natCast_val_eq_castHom hdiv] at hxy
  have hdec : ∀ x ∈ ({0, 1, 5} : Finset (ZMod 6)), ∀ y ∈ ({0, 1, 5} : Finset (ZMod 6)),
      (x.val : ZMod 3) = (y.val : ZMod 3) → x = y := by decide
  exact hdec x hx y hy hxy

/-- Positive benchmark check on $\mathbb{Z}/6\mathbb{Z}$: the non-subgroup residue transversal
$\{0, 1, 5\} \subseteq \mathbb{Z}/6\mathbb{Z}$ modulo $3$ is cyclic spectral. -/
theorem isCyclicSpectral_zmod_six_transversal :
    IsCyclicSpectral ({0, 1, 5} : Finset (ZMod 6)) :=
  (isCyclicSpectral_iff_exists_dvd_bijOn_castHom squarefree_six
    (by decide : ({0, 1, 5} : Finset (ZMod 6)).card = 3)).mpr
    ⟨⟨2, rfl⟩, bijOn_castHom_zmod_six_transversal⟩

/-- Positive benchmark check on $\mathbb{Z}/6\mathbb{Z}$: the non-subgroup residue transversal
$\{0, 1, 5\} \subseteq \mathbb{Z}/6\mathbb{Z}$ tiles $\mathbb{Z}/6\mathbb{Z}$. -/
theorem tilesCyclic_zmod_six_transversal :
    TilesCyclic ({0, 1, 5} : Finset (ZMod 6)) :=
  (isCyclicSpectral_iff_tilesCyclic squarefree_six _).mp isCyclicSpectral_zmod_six_transversal

/-- Positive benchmark check on $\mathbb{Z}/6\mathbb{Z}$: $\{0, 1, 5\}$ tiles
$\mathbb{Z}/6\mathbb{Z}$ with canonical subgroup complement `subgroupMultiples 6 3`
($3\mathbb{Z}_6 = \{0, 3\}$). -/
theorem isTiling_subgroupMultiples_zmod_six_transversal :
    ZMod.IsTiling ({0, 1, 5} : Finset (ZMod 6)) (subgroupMultiples 6 3) :=
  (isTiling_subgroupMultiples_and_isCyclicSpectralPair_of_isCyclicSpectral squarefree_six
    (by decide : ({0, 1, 5} : Finset (ZMod 6)).card = 3)
    isCyclicSpectral_zmod_six_transversal).1

/-- Positive benchmark check on $\mathbb{Z}/6\mathbb{Z}$: $\{0, 1, 5\}$ forms a cyclic spectral
pair with `standardCyclicSpectrum 6 3` ($2\{0, 1, 2\} = \{0, 2, 4\}$). -/
theorem isCyclicSpectralPair_standardCyclicSpectrum_zmod_six_transversal :
    IsCyclicSpectralPair ({0, 1, 5} : Finset (ZMod 6)) (standardCyclicSpectrum 6 3) :=
  (isTiling_subgroupMultiples_and_isCyclicSpectralPair_of_isCyclicSpectral squarefree_six
    (by decide : ({0, 1, 5} : Finset (ZMod 6)).card = 3)
    isCyclicSpectral_zmod_six_transversal).2

/-- Positive benchmark check on $\mathbb{Z}/6\mathbb{Z}$ in the general finite-abelian formulation:
$\{0, 1, 5\}$ is both abelian spectral and a translational group tile. -/
theorem isAbelianSpectral_and_tilesGroup_zmod_six_transversal :
    IsAbelianSpectral ({0, 1, 5} : Finset (ZMod 6)) ∧
      TilesGroup ({0, 1, 5} : Finset (ZMod 6)) :=
  ⟨(isCyclicSpectral_iff_isAbelianSpectral _).mp isCyclicSpectral_zmod_six_transversal,
    tilesCyclic_iff_tilesGroup.mp tilesCyclic_zmod_six_transversal⟩

/-- Packaged non-subgroup transversal witness in $\mathbb{Z}/6\mathbb{Z}$: $A = \{0, 1, 5\}$ has
cardinality $3 \mid 6$, is not closed under addition ($1 \in A$ while $1 + 1 = 2 \notin A$), is
cyclic spectral, tiles $\mathbb{Z}/6\mathbb{Z}$ by `subgroupMultiples 6 3`, and admits the
canonical spectrum `standardCyclicSpectrum 6 3`. -/
theorem exists_non_subgroup_spectral_tile_zmod_six :
    ∃ A : Finset (ZMod 6),
      Squarefree 6 ∧
      A.card = 3 ∧
      ((1 : ZMod 6) ∈ A ∧ (1 : ZMod 6) + 1 ∉ A) ∧
      IsCyclicSpectral A ∧
      ZMod.IsTiling A (subgroupMultiples 6 3) ∧
      IsCyclicSpectralPair A (standardCyclicSpectrum 6 3) :=
  ⟨{0, 1, 5}, squarefree_six, by decide, ⟨by decide, by decide⟩,
    isCyclicSpectral_zmod_six_transversal,
    isTiling_subgroupMultiples_zmod_six_transversal,
    isCyclicSpectralPair_standardCyclicSpectrum_zmod_six_transversal⟩

/-- Negative divisor-cardinality benchmark check on $\mathbb{Z}/6\mathbb{Z}$: although
$|\{0, 1, 3\}| = 3 \mid 6$, the elements $0$ and $3$ collide modulo $3$, so $\{0, 1, 3\}$ is not
cyclic spectral in $\mathbb{Z}/6\mathbb{Z}$. -/
theorem not_isCyclicSpectral_zmod_six_collision :
    ¬ IsCyclicSpectral ({0, 1, 3} : Finset (ZMod 6)) := by
  intro hspec
  obtain ⟨hdiv, hbij⟩ :=
    (isCyclicSpectral_iff_exists_dvd_bijOn_castHom squarefree_six
      (by decide : ({0, 1, 3} : Finset (ZMod 6)).card = 3)).mp hspec
  have h0 : (0 : ZMod 6) ∈ ({0, 1, 3} : Finset (ZMod 6)) := by decide
  have h3 : (3 : ZMod 6) ∈ ({0, 1, 3} : Finset (ZMod 6)) := by decide
  have hcast : ZMod.castHom hdiv (ZMod 3) (0 : ZMod 6) =
      ZMod.castHom hdiv (ZMod 3) (3 : ZMod 6) := by
    rw [← ZMod.natCast_val_eq_castHom hdiv, ← ZMod.natCast_val_eq_castHom hdiv]
    decide
  have heq : (0 : ZMod 6) = (3 : ZMod 6) := hbij.injOn h0 h3 hcast
  exact (by decide : (0 : ZMod 6) ≠ 3) heq

/-- Negative divisor-cardinality benchmark check on $\mathbb{Z}/6\mathbb{Z}$: $\{0, 1, 3\}$ does
not tile $\mathbb{Z}/6\mathbb{Z}$ because $0$ and $3$ share residue $0$ modulo $3$. -/
theorem not_tilesCyclic_zmod_six_collision :
    ¬ TilesCyclic ({0, 1, 3} : Finset (ZMod 6)) := fun htil ↦
  not_isCyclicSpectral_zmod_six_collision
    ((isCyclicSpectral_iff_tilesCyclic squarefree_six _).mpr htil)

/-- General finite-abelian form of the negative collision benchmark on $\mathbb{Z}/6\mathbb{Z}$:
$\{0, 1, 3\}$ is neither abelian spectral nor a translational group tile. -/
theorem not_isAbelianSpectral_and_not_tilesGroup_zmod_six_collision :
    ¬ IsAbelianSpectral ({0, 1, 3} : Finset (ZMod 6)) ∧
      ¬ TilesGroup ({0, 1, 3} : Finset (ZMod 6)) :=
  ⟨fun h ↦ not_isCyclicSpectral_zmod_six_collision
      ((isCyclicSpectral_iff_isAbelianSpectral _).mpr h),
    fun h ↦ not_tilesCyclic_zmod_six_collision (tilesCyclic_iff_tilesGroup.mpr h)⟩

/-- Negative non-divisor benchmark check on $\mathbb{Z}/6\mathbb{Z}$: $\{0, 1, 2, 3\}$ has
cardinality $4 \nmid 6$ and is therefore not cyclic spectral in $\mathbb{Z}/6\mathbb{Z}$. -/
theorem not_isCyclicSpectral_zmod_six_card_four :
    ¬ IsCyclicSpectral ({0, 1, 2, 3} : Finset (ZMod 6)) := by
  intro hspec
  have hdvd : ({0, 1, 2, 3} : Finset (ZMod 6)).card ∣ 6 :=
    card_dvd_of_isCyclicSpectral squarefree_six hspec
  have hcard : ({0, 1, 2, 3} : Finset (ZMod 6)).card = 4 := by decide
  rw [hcard] at hdvd
  exact (by decide : ¬ 4 ∣ 6) hdvd

/-- Negative non-divisor benchmark check on $\mathbb{Z}/6\mathbb{Z}$: $\{0, 1, 2, 3\}$ has
cardinality $4 \nmid 6$ and therefore does not tile $\mathbb{Z}/6\mathbb{Z}$. -/
theorem not_tilesCyclic_zmod_six_card_four :
    ¬ TilesCyclic ({0, 1, 2, 3} : Finset (ZMod 6)) := fun htil ↦
  not_isCyclicSpectral_zmod_six_card_four
    ((isCyclicSpectral_iff_tilesCyclic squarefree_six _).mpr htil)

/-- General finite-abelian form of the negative non-divisor benchmark on $\mathbb{Z}/6\mathbb{Z}$:
$\{0, 1, 2, 3\}$ is neither abelian spectral nor a translational group tile. -/
theorem not_isAbelianSpectral_and_not_tilesGroup_zmod_six_card_four :
    ¬ IsAbelianSpectral ({0, 1, 2, 3} : Finset (ZMod 6)) ∧
      ¬ TilesGroup ({0, 1, 2, 3} : Finset (ZMod 6)) :=
  ⟨fun h ↦ not_isCyclicSpectral_zmod_six_card_four
      ((isCyclicSpectral_iff_isAbelianSpectral _).mpr h),
    fun h ↦ not_tilesCyclic_zmod_six_card_four (tilesCyclic_iff_tilesGroup.mpr h)⟩

end ZModSixBenchmarks

end Papers.arxiv_2610_02218
