module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnus Boman, "A Catalogue of Properties of
   Binary Relations: Entailments, Incompatibilities, and Independence Results", arXiv:2609.13317
   (v1), https://arxiv.org/abs/2609.13317. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13317.Entailments

/-!
# Incompatibility, Forced Degeneracy, and Finite-Domain Strict Orders

This module formalizes Section 6 of `arXiv:2609.13317v1`:
- **Unsatisfiable combinations**: on non-empty domains,
  $\mathbf{P1}+\mathbf{P2}$, $\mathbf{P1}+\mathbf{P6}$, $\mathbf{P1}+\mathbf{P8}$,
  $\mathbf{P2}+\mathbf{P11}$, $\mathbf{P6}+\mathbf{P11}$, and $\mathbf{P8}+\mathbf{P11}$ are jointly
  unsatisfiable.
- **Pairs and triples forcing $R = \varnothing$**: $\mathbf{P4}+\mathbf{P6}$,
  $\mathbf{P2}+\mathbf{P13}$, $\mathbf{P8}+\mathbf{P10}$, $\mathbf{P6}+\mathbf{P13}$,
  $\mathbf{P8}+\mathbf{P13}$, and $\mathbf{P7}+\mathbf{P8}+\mathbf{P14}$ each force
  $R = \varnothing$ and hence the full eleven-property empty-relation profile.
- **Composable-pair elimination** (, Example 6.4, ):
  $\mathbf{P7}+\mathbf{P8} \Longleftrightarrow R ; R = \varnothing$, realized by a non-empty
  single-edge relation on a two-point domain, whereas $\mathbf{P3}+\mathbf{P7}+\mathbf{P8}$ is
  unsatisfiable on non-empty domains.
- **Finite-domain strengthening**: on
  finite non-empty domains, $\mathbf{P2}+\mathbf{P3}+\mathbf{P7}$ is unsatisfiable, while
  $\mathbf{P2}+\mathbf{P7}+\mathbf{P10}$ and $\mathbf{P2}+\mathbf{P7}+\mathbf{P14}$ hold iff
  $R = \varnothing$.

## Main declarations

- `not_isRefl_and_isIrrefl`, `not_isRefl_and_isAsymm`, `not_isRefl_and_isAntiTrans`,
  `not_isIrrefl_and_isStronglyConnex`, `not_isAsymm_and_isStronglyConnex`,
  `not_isAntiTrans_and_isStronglyConnex`.
- `eq_empty_of_isSymm_of_isAsymm`, `eq_empty_of_isIrrefl_of_isEuclidean`,
  `eq_empty_of_isAntiTrans_of_isDense`, `eq_empty_of_isAsymm_of_isEuclidean`,
  `eq_empty_of_isAntiTrans_of_isEuclidean`.
- `isTrans_and_isAntiTrans_iff_comp_self_eq_empty`,
  `exists_nonempty_isTrans_and_isAntiTrans`, `not_isSerial_and_isTrans_and_isAntiTrans`.
- `eq_empty_of_comp_self_eq_empty_of_isConvergent`,
  `eq_empty_of_isTrans_of_isAntiTrans_of_isConvergent`, `tfae_eq_empty`,
  `empty_profile_of_force_empty`.
- `not_isIrrefl_and_isSerial_and_isTrans_of_finite`,
  `isIrrefl_and_isTrans_and_isDense_iff_eq_empty_of_finite`,
  `isIrrefl_and_isTrans_and_isConvergent_iff_eq_empty_of_finite`.

## Source correspondence

- `binary_relations_catalogue_Final.tex`: `not_isRefl_and_isIrrefl`,
  `not_isRefl_and_isAsymm`, `not_isRefl_and_isAntiTrans`, `not_isIrrefl_and_isStronglyConnex`,
  `not_isAsymm_and_isStronglyConnex`, `not_isAntiTrans_and_isStronglyConnex`,
  `eq_empty_of_isSymm_of_isAsymm`, `eq_empty_of_isIrrefl_of_isEuclidean`,
  `eq_empty_of_isAntiTrans_of_isDense`, `eq_empty_of_isAsymm_of_isEuclidean`,
  `eq_empty_of_isAntiTrans_of_isEuclidean`, `isTrans_and_isAntiTrans_iff_comp_self_eq_empty`,
  `exists_nonempty_isTrans_and_isAntiTrans`, `not_isSerial_and_isTrans_and_isAntiTrans`,
  `eq_empty_of_comp_self_eq_empty_of_isConvergent`,
  `eq_empty_of_isTrans_of_isAntiTrans_of_isConvergent`, `eq_empty_iff_isSymm_and_isAsymm`,
  `eq_empty_iff_isIrrefl_and_isEuclidean`, `eq_empty_iff_isAntiTrans_and_isDense`,
  `eq_empty_iff_isTrans_and_isAntiTrans_and_isConvergent`, `tfae_eq_empty`,
  `empty_profile_of_force_empty`, `not_isIrrefl_and_isSerial_and_isTrans_of_finite`,
  `isIrrefl_and_isTrans_and_isDense_iff_eq_empty_of_finite`,
  `isIrrefl_and_isTrans_and_isConvergent_iff_eq_empty_of_finite`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13317

open SetRel

universe u

section Incompatibilities

variable {D : Type u}

/-! ### Section 6: Unsatisfiable combinations and empty-relation forcing -/

/-- On a non-empty domain $D$, reflexivity and irreflexivity ($\mathbf{P1} + \mathbf{P2}$) are
jointly unsatisfiable. -/
theorem not_isRefl_and_isIrrefl [Nonempty D] (R : SetRel D D) :
    ¬ (R.IsRefl ∧ R.IsIrrefl) := by
  obtain ⟨x⟩ := ‹Nonempty D›
  exact fun ⟨h1, h2⟩ ↦ h2.irrefl x (h1.refl x)

/-- On a non-empty domain $D$, reflexivity and asymmetry ($\mathbf{P1} + \mathbf{P6}$) are jointly
unsatisfiable. -/
theorem not_isRefl_and_isAsymm [Nonempty D] (R : SetRel D D) :
    ¬ (R.IsRefl ∧ IsAsymm R) :=
  fun ⟨h1, h6⟩ ↦ not_isRefl_and_isIrrefl R ⟨h1, isIrrefl_of_isAsymm h6⟩

/-- On a non-empty domain $D$, reflexivity and anti-transitivity ($\mathbf{P1} + \mathbf{P8}$) are
jointly unsatisfiable. -/
theorem not_isRefl_and_isAntiTrans [Nonempty D] (R : SetRel D D) :
    ¬ (R.IsRefl ∧ IsAntiTrans R) :=
  fun ⟨h1, h8⟩ ↦ not_isRefl_and_isIrrefl R ⟨h1, isIrrefl_of_isAntiTrans h8⟩

/-- On a non-empty domain $D$, irreflexivity and strong connexity ($\mathbf{P2} + \mathbf{P11}$) are
jointly unsatisfiable. -/
theorem not_isIrrefl_and_isStronglyConnex [Nonempty D] (R : SetRel D D) :
    ¬ (R.IsIrrefl ∧ IsStronglyConnex R) :=
  fun ⟨h2, h11⟩ ↦ not_isRefl_and_isIrrefl R ⟨isRefl_of_isStronglyConnex h11, h2⟩

/-- On a non-empty domain $D$, asymmetry and strong connexity ($\mathbf{P6} + \mathbf{P11}$) are
jointly unsatisfiable. -/
theorem not_isAsymm_and_isStronglyConnex [Nonempty D] (R : SetRel D D) :
    ¬ (IsAsymm R ∧ IsStronglyConnex R) :=
  fun ⟨h6, h11⟩ ↦ not_isIrrefl_and_isStronglyConnex R ⟨isIrrefl_of_isAsymm h6, h11⟩

/-- On a non-empty domain $D$, anti-transitivity and strong connexity ($\mathbf{P8} + \mathbf{P11}$)
are jointly unsatisfiable. -/
theorem not_isAntiTrans_and_isStronglyConnex [Nonempty D] (R : SetRel D D) :
    ¬ (IsAntiTrans R ∧ IsStronglyConnex R) :=
  fun ⟨h8, h11⟩ ↦ not_isIrrefl_and_isStronglyConnex R ⟨isIrrefl_of_isAntiTrans h8, h11⟩

/-- Symmetry and asymmetry ($\mathbf{P4} + \mathbf{P6}$) force $R = \varnothing$. -/
theorem eq_empty_of_isSymm_of_isAsymm {R : SetRel D D}
    (h4 : R.IsSymm) (h6 : IsAsymm R) : R = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact fun ⟨x, y⟩ hxy ↦ h6 hxy (h4.symm _ _ hxy)

/-- Irreflexivity and Euclideanness ($\mathbf{P2} + \mathbf{P13}$) force $R = \varnothing$. -/
theorem eq_empty_of_isIrrefl_of_isEuclidean {R : SetRel D D}
    (h2 : R.IsIrrefl) (h13 : R.IsEuclidean) : R = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact fun ⟨_, y⟩ hxy ↦ h2.irrefl y (h13 hxy hxy)

/-- Anti-transitivity and density ($\mathbf{P8} + \mathbf{P10}$) force $R = \varnothing$. -/
theorem eq_empty_of_isAntiTrans_of_isDense {R : SetRel D D}
    (h8 : IsAntiTrans R) (h10 : IsDense R) : R = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro ⟨x, y⟩ hxy
  obtain ⟨z, hxz, hzy⟩ := h10 hxy
  exact h8 hxz hzy hxy

/-- Asymmetry and Euclideanness ($\mathbf{P6} + \mathbf{P13}$) force $R = \varnothing$. -/
theorem eq_empty_of_isAsymm_of_isEuclidean {R : SetRel D D}
    (h6 : IsAsymm R) (h13 : R.IsEuclidean) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isEuclidean (isIrrefl_of_isAsymm h6) h13

/-- Anti-transitivity and Euclideanness ($\mathbf{P8} + \mathbf{P13}$) force $R = \varnothing$. -/
theorem eq_empty_of_isAntiTrans_of_isEuclidean {R : SetRel D D}
    (h8 : IsAntiTrans R) (h13 : R.IsEuclidean) : R = ∅ :=
  eq_empty_of_isIrrefl_of_isEuclidean (isIrrefl_of_isAntiTrans h8) h13

/-- A binary relation is both transitive and anti-transitive ($\mathbf{P7} + \mathbf{P8}$) if and
only if it has no composable pair ($R ; R = \varnothing$). -/
theorem isTrans_and_isAntiTrans_iff_comp_self_eq_empty {R : SetRel D D} :
    R.IsTrans ∧ IsAntiTrans R ↔ R ○ R = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun ⟨h7, h8⟩ ⟨x, z⟩ ⟨y, hxy, hyz⟩ ↦ h8 hxy hyz (h7.trans _ _ _ hxy hyz),
    fun h ↦ ⟨⟨fun x y z hxy hyz ↦ False.elim (h (x, z) ⟨y, hxy, hyz⟩)⟩,
      fun x y z hxy hyz _ ↦ h (x, z) ⟨y, hxy, hyz⟩⟩⟩

/-- There exists a non-empty binary relation on a two-element domain in any universe `u`
satisfying both transitivity ($\mathbf{P7}$) and anti-transitivity ($\mathbf{P8}$). -/
theorem exists_nonempty_isTrans_and_isAntiTrans :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      R.Nonempty ∧ R.IsTrans ∧ IsAntiTrans R := by
  refine ⟨ULift.{u} Bool, inferInstance, {(ULift.up false, ULift.up true)},
    ⟨(ULift.up false, ULift.up true), rfl⟩, SetRel.isTrans_singleton _, ?_⟩
  intro x y z hxy hyz
  simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hxy hyz
  exact False.elim (Bool.false_ne_true (congrArg ULift.down (hyz.1.symm.trans hxy.2)))

/-- On a non-empty domain $D$, seriality, transitivity, and anti-transitivity
($\mathbf{P3} + \mathbf{P7} + \mathbf{P8}$) are jointly unsatisfiable. -/
theorem not_isSerial_and_isTrans_and_isAntiTrans [Nonempty D] (R : SetRel D D) :
    ¬ (R.IsSerial ∧ R.IsTrans ∧ IsAntiTrans R) := by
  obtain ⟨x⟩ := ‹Nonempty D›
  rintro ⟨h3, h7, h8⟩
  obtain ⟨y, hxy⟩ := h3 x
  obtain ⟨z, hyz⟩ := h3 y
  exact h8 hxy hyz (h7.trans _ _ _ hxy hyz)

/-- If $R ; R = \varnothing$ and $R$ is convergent ($\mathbf{P14}$), then $R = \varnothing$. -/
theorem eq_empty_of_comp_self_eq_empty_of_isConvergent {R : SetRel D D}
    (hcomp : R ○ R = ∅) (h14 : IsConvergent R) : R = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem] at hcomp ⊢
  intro ⟨x, y⟩ hxy
  obtain ⟨w, hyw, _⟩ := h14 hxy hxy
  exact hcomp (x, w) ⟨y, hxy, hyw⟩

/-- Transitivity, anti-transitivity, and convergence ($\mathbf{P7} + \mathbf{P8} + \mathbf{P14}$)
force $R = \varnothing$. -/
theorem eq_empty_of_isTrans_of_isAntiTrans_of_isConvergent {R : SetRel D D}
    (h7 : R.IsTrans) (h8 : IsAntiTrans R) (h14 : IsConvergent R) : R = ∅ :=
  eq_empty_of_comp_self_eq_empty_of_isConvergent
    (isTrans_and_isAntiTrans_iff_comp_self_eq_empty.mp ⟨h7, h8⟩) h14

/-- Characterization of the empty relation via $\mathbf{P4} + \mathbf{P6}$:
$R = \varnothing \Longleftrightarrow R.\mathrm{IsSymm} \land \mathrm{IsAsymm}\ R$. -/
theorem eq_empty_iff_isSymm_and_isAsymm {R : SetRel D D} :
    R = ∅ ↔ R.IsSymm ∧ IsAsymm R :=
  ⟨fun h ↦ h ▸ ⟨SetRel.isSymm_empty, isAsymm_empty⟩,
    fun ⟨h4, h6⟩ ↦ eq_empty_of_isSymm_of_isAsymm h4 h6⟩

/-- Characterization of the empty relation via $\mathbf{P2} + \mathbf{P13}$:
$R = \varnothing \Longleftrightarrow R.\mathrm{IsIrrefl} \land R.\mathrm{IsEuclidean}$. -/
theorem eq_empty_iff_isIrrefl_and_isEuclidean {R : SetRel D D} :
    R = ∅ ↔ R.IsIrrefl ∧ R.IsEuclidean :=
  ⟨fun h ↦ h ▸ ⟨isIrrefl_empty, isEuclidean_empty⟩,
    fun ⟨h2, h13⟩ ↦ eq_empty_of_isIrrefl_of_isEuclidean h2 h13⟩

/-- Characterization of the empty relation via $\mathbf{P8} + \mathbf{P10}$:
$R = \varnothing \Longleftrightarrow \mathrm{IsAntiTrans}\ R \land \mathrm{IsDense}\ R$. -/
theorem eq_empty_iff_isAntiTrans_and_isDense {R : SetRel D D} :
    R = ∅ ↔ IsAntiTrans R ∧ IsDense R :=
  ⟨fun h ↦ h ▸ ⟨isAntiTrans_empty, isDense_empty⟩,
    fun ⟨h8, h10⟩ ↦ eq_empty_of_isAntiTrans_of_isDense h8 h10⟩

/-- Characterization of the empty relation via $\mathbf{P7} + \mathbf{P8} + \mathbf{P14}$:
$R = \varnothing \Longleftrightarrow R.\mathrm{IsTrans} \land \mathrm{IsAntiTrans}\ R \land
\mathrm{IsConvergent}\ R$. -/
theorem eq_empty_iff_isTrans_and_isAntiTrans_and_isConvergent {R : SetRel D D} :
    R = ∅ ↔ R.IsTrans ∧ IsAntiTrans R ∧ IsConvergent R :=
  ⟨fun h ↦ h ▸ ⟨SetRel.isTrans_empty, isAntiTrans_empty, isConvergent_empty⟩,
    fun ⟨h7, h8, h14⟩ ↦ eq_empty_of_isTrans_of_isAntiTrans_of_isConvergent h7 h8 h14⟩

/-- Five-way `List.TFAE` characterization of the empty relation: $R = \varnothing$, $\mathbf{P4}
+ \mathbf{P6}$,
$\mathbf{P2} + \mathbf{P13}$, $\mathbf{P8} + \mathbf{P10}$, and
$\mathbf{P7} + \mathbf{P8} + \mathbf{P14}$. -/
theorem tfae_eq_empty (R : SetRel D D) :
    List.TFAE
      [R = ∅,
       R.IsSymm ∧ IsAsymm R,
       R.IsIrrefl ∧ R.IsEuclidean,
       IsAntiTrans R ∧ IsDense R,
       R.IsTrans ∧ IsAntiTrans R ∧ IsConvergent R] := by
  tfae_have 1 ↔ 2 := eq_empty_iff_isSymm_and_isAsymm
  tfae_have 1 ↔ 3 := eq_empty_iff_isIrrefl_and_isEuclidean
  tfae_have 1 ↔ 4 := eq_empty_iff_isAntiTrans_and_isDense
  tfae_have 1 ↔ 5 := eq_empty_iff_isTrans_and_isAntiTrans_and_isConvergent
  tfae_finish

/-- Whenever $R$ satisfies any of the four empty-relation-forcing property combinations
($\mathbf{P4} + \mathbf{P6}$, $\mathbf{P2} + \mathbf{P13}$, $\mathbf{P8} + \mathbf{P10}$, or
$\mathbf{P7} + \mathbf{P8} + \mathbf{P14}$), $R$ satisfies all eleven positive empty-relation
properties $\mathbf{P2}$, $\mathbf{P4}$, $\mathbf{P5}$, $\mathbf{P6}$, $\mathbf{P7}$, $\mathbf{P8}$,
$\mathbf{P9}$, $\mathbf{P10}$, $\mathbf{P13}$, $\mathbf{P14}$, and $\mathbf{P15}$. -/
theorem empty_profile_of_force_empty {R : SetRel D D}
    (h : (R.IsSymm ∧ IsAsymm R) ∨ (R.IsIrrefl ∧ R.IsEuclidean) ∨
      (IsAntiTrans R ∧ IsDense R) ∨ (R.IsTrans ∧ IsAntiTrans R ∧ IsConvergent R)) :
    R.IsIrrefl ∧ R.IsSymm ∧ PaperLib.SetRel.IsAntisymm R ∧ IsAsymm R ∧ R.IsTrans ∧
      IsAntiTrans R ∧ IsNegTrans R ∧ IsDense R ∧ R.IsEuclidean ∧ IsConvergent R ∧
      IsWeaklyConnex R := by
  have hR : R = ∅ := by
    rcases h with ⟨h4, h6⟩ | ⟨h2, h13⟩ | ⟨h8, h10⟩ | ⟨h7, h8, h14⟩
    · exact eq_empty_of_isSymm_of_isAsymm h4 h6
    · exact eq_empty_of_isIrrefl_of_isEuclidean h2 h13
    · exact eq_empty_of_isAntiTrans_of_isDense h8 h10
    · exact eq_empty_of_isTrans_of_isAntiTrans_of_isConvergent h7 h8 h14
  subst hR
  exact ⟨isIrrefl_empty, SetRel.isSymm_empty, isAntisymm_empty, isAsymm_empty,
    SetRel.isTrans_empty, isAntiTrans_empty, isNegTrans_empty, isDense_empty, isEuclidean_empty,
    isConvergent_empty, isWeaklyConnex_empty⟩

/-! ### Section 6.1: Finite-domain strict-order degeneracy -/

/-- On a finite non-empty domain $D$, no binary relation can be simultaneously irreflexive, serial,
and transitive ($\mathbf{P2} + \mathbf{P3} + \mathbf{P7}$ is unsatisfiable on finite non-empty
domains). -/
theorem not_isIrrefl_and_isSerial_and_isTrans_of_finite [Finite D] [Nonempty D]
    (R : SetRel D D) : ¬ (R.IsIrrefl ∧ R.IsSerial ∧ R.IsTrans) := by
  rintro ⟨h2, h3, h7⟩
  obtain ⟨x₀⟩ := ‹Nonempty D›
  have : IsTrans D (· ~[R.inv] ·) := ⟨fun _ _ _ hxy hyz ↦ h7.trans _ _ _ hyz hxy⟩
  have : Std.Irrefl (· ~[R.inv] ·) := ⟨fun x hx ↦ h2.irrefl x hx⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl (α := D) (· ~[R.inv] ·)
  exact Acc.recOn (wf.apply x₀) fun x _ ih ↦ by
    obtain ⟨y, hxy⟩ := h3 x
    exact ih y hxy

/-- On a finite domain $D$, a binary relation is irreflexive, transitive, and dense
($\mathbf{P2} + \mathbf{P7} + \mathbf{P10}$) if and only if it is empty. -/
theorem isIrrefl_and_isTrans_and_isDense_iff_eq_empty_of_finite [Finite D] {R : SetRel D D} :
    R.IsIrrefl ∧ R.IsTrans ∧ IsDense R ↔ R = ∅ := by
  refine ⟨fun ⟨h2, h7, h10⟩ ↦ ?_,
    fun h ↦ h ▸ ⟨isIrrefl_empty, SetRel.isTrans_empty, isDense_empty⟩⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro ⟨x₀, y₀⟩ hxy₀
  let S := {y : D // (x₀, y) ∈ R}
  have : Nonempty S := ⟨⟨y₀, hxy₀⟩⟩
  let R' : SetRel S S := {(u, v) | (v.1, u.1) ∈ R}
  have h2' : R'.IsIrrefl := ⟨fun u hu ↦ h2.irrefl u.1 hu⟩
  have h7' : R'.IsTrans := ⟨fun _ _ _ huv hvw ↦ h7.trans _ _ _ hvw huv⟩
  have h3' : R'.IsSerial := by
    intro u
    obtain ⟨z, hxz, hzu⟩ := h10 u.2
    exact ⟨⟨z, hxz⟩, hzu⟩
  exact not_isIrrefl_and_isSerial_and_isTrans_of_finite R' ⟨h2', h3', h7'⟩

/-- On a finite domain $D$, a binary relation is irreflexive, transitive, and convergent
($\mathbf{P2} + \mathbf{P7} + \mathbf{P14}$) if and only if it is empty. -/
theorem isIrrefl_and_isTrans_and_isConvergent_iff_eq_empty_of_finite [Finite D] {R : SetRel D D} :
    R.IsIrrefl ∧ R.IsTrans ∧ IsConvergent R ↔ R = ∅ := by
  refine ⟨fun ⟨h2, h7, h14⟩ ↦ ?_,
    fun h ↦ h ▸ ⟨isIrrefl_empty, SetRel.isTrans_empty, isConvergent_empty⟩⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro ⟨x₀, y₀⟩ hxy₀
  let S := {y : D // ∃ x : D, (x, y) ∈ R}
  have : Nonempty S := ⟨⟨y₀, x₀, hxy₀⟩⟩
  let R' : SetRel S S := {(u, v) | (u.1, v.1) ∈ R}
  have h2' : R'.IsIrrefl := ⟨fun u hu ↦ h2.irrefl u.1 hu⟩
  have h7' : R'.IsTrans := ⟨fun _ _ _ huv hvw ↦ h7.trans _ _ _ huv hvw⟩
  have h3' : R'.IsSerial := by
    intro u
    obtain ⟨x, hxu⟩ := u.2
    obtain ⟨w, huw, _⟩ := h14 hxu hxu
    exact ⟨⟨w, u.1, huw⟩, huw⟩
  exact not_isIrrefl_and_isSerial_and_isTrans_of_finite R' ⟨h2', h3', h7'⟩

end Incompatibilities

end Papers.arxiv_2609_13317
