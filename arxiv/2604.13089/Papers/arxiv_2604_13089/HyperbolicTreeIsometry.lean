module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2604_13089.AsymptoticTreeSpace

/-!
# Isometric Embedding of `H_{0,M}` into `F_M` (Theorem 4.1)

This module formalizes Theorem 4.1 of Alexander Shnirelman's paper *On the Structure of Asymptotic
Space of the Lobachevsky Plane* (`arXiv:2604.13089v1`, `main.tex:509–571`):
- **Spectral map `toAsymptoticFunctionData`**: maps each point $x = (\rho, \varphi) \in Y$ of the
  finite hyperbolic galaxy to the truncated spectral pair
  $(f_\varphi|_{[\lambda(e^{-\rho}), \lambda_0]},\, \lambda(e^{-\rho})) \in \mathcal{F}_M$,
  proving reverse well-orderedness (`wellFounded_circleSpectralCoeff`) and the cardinality bound
  (`card_circleSpectralCoeff_lt`).
- **First differing class lemma** (`first_differing_class_spec`, `main.tex:520–535`): for any
  distinct $u, v \in K$, $\tilde{\lambda} = \lambda(u - v)$ is the maximum Archimedean class in
  $\Lambda$ where $f_u(\lambda) \ne f_v(\lambda)$.
- **Distance identity `(4.7)` and Theorem 4.1** (`theorem_4_1_dist_eq`, `HyperbolicAsympSpace`,
  `hyperbolicToTreeSpace`, `theorem_4_1_isometry`, `main.tex:509–571`): proves
  $\mathrm{st}\,d_\varepsilon(x_1, x_2) =
  \delta((f_{\varphi_1}, \lambda_1), (f_{\varphi_2}, \lambda_2))$
  across all angle/height regimes and deduces that $\mathcal{H}_{0,M}$ embeds isometrically into
  $\mathcal{F}_M$.

## Main declarations

- `Papers.«arxiv-2604.13089».wellFounded_circleSpectralCoeff`,
  `Papers.«arxiv-2604.13089».card_circleSpectralCoeff_lt`,
  `Papers.«arxiv-2604.13089».toAsymptoticFunctionData`: spectral realization of
  $Y \to \mathcal{F}_M$.
- `Papers.«arxiv-2604.13089».first_differing_class_spec`: characterization of $\lambda(u - v)$ as
  the highest differing spectral class.
- `Papers.«arxiv-2604.13089».theorem_4_1_dist_eq`,
  `Papers.«arxiv-2604.13089».HyperbolicAsympSpace`,
  `Papers.«arxiv-2604.13089».hyperbolicToTreeSpace`,
  `Papers.«arxiv-2604.13089».theorem_4_1_isometry`: **Theorem 4.1**.

## Source correspondence

- `main.tex`, Section 4 (`main.tex:509–571`): equations
  `(4.7)–(4.15)` and Theorem 4.1.
-/

@[expose] public section

open ArchimedeanClass Ordinal Cardinal

namespace Papers.arxiv_2604_13089

section HyperbolicToTreeEmbedding

universe u

variable (K : Type u) [LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]

/-- Support of `circleSpectralCoeff K φ` embeds into
`spectrumSet K (circleInfinitesimalPart K φ)`, so it is reverse well-ordered and has cardinality
$< |{}^*\mathbb{R}|$. -/
theorem wellFounded_circleSpectralCoeff (φ : NonstandardCircle K) :
    WellFounded
      (fun a b : {l : ArchClassGroup K // circleSpectralCoeff K φ l ≠ 0} ↦ b.1 < a.1) := by
  let x := circleInfinitesimalPart K φ
  have hmem_spec : ∀ a : {l : ArchClassGroup K // circleSpectralCoeff K φ l ≠ 0},
      a.1 ∈ spectrumSet K x := by
    intro a
    by_contra hnot
    apply a.2
    rw [circleSpectralCoeff_def]
    split_ifs with hlt
    · exact spectralCoeff_eq_zero_of_notMem K hnot
    · rfl
  let toOrd : {l : ArchClassGroup K // circleSpectralCoeff K φ l ≠ 0} →
      Set.Iio (decompositionLength K x) :=
    fun a ↦ Classical.choose (hmem_spec a)
  have htoOrd_spec : ∀ a, classSeq K (toOrd a).1 x = a.1 :=
    fun a ↦ Classical.choose_spec (hmem_spec a)
  refine Subrelation.wf (r := InvImage (· < ·) (fun a ↦ (toOrd a).1)) ?_
    (InvImage.wf _ wellFounded_lt)
  intro a b hab
  change (toOrd a).1 < (toOrd b).1
  rcases lt_trichotomy (toOrd a).1 (toOrd b).1 with hlt | heq | hgt
  · exact hlt
  · exfalso
    have hcl_eq : a.1 = b.1 := by rw [← htoOrd_spec a, ← htoOrd_spec b, heq]
    rw [hcl_eq] at hab
    exact lt_irrefl _ hab
  · exfalso
    have hna : remSeq K (toOrd a).1 x ≠ 0 :=
      remSeq_ne_zero_of_lt_decompositionLength K (toOrd a).2
    have hanti : a.1 < b.1 := by
      have h1 := classSeq_strictAnti K hgt hna
      rwa [htoOrd_spec a, htoOrd_spec b] at h1
    exact hab.asymm hanti

theorem card_circleSpectralCoeff_lt (φ : NonstandardCircle K) :
    #{l : ArchClassGroup K // circleSpectralCoeff K φ l ≠ 0} < #K := by
  let x := circleInfinitesimalPart K φ
  have hmem_spec : ∀ a : {l : ArchClassGroup K // circleSpectralCoeff K φ l ≠ 0},
      a.1 ∈ spectrumSet K x := by
    intro a
    by_contra hnot
    apply a.2
    rw [circleSpectralCoeff_def]
    split_ifs with hlt
    · exact spectralCoeff_eq_zero_of_notMem K hnot
    · rfl
  have hle : #{l : ArchClassGroup K // circleSpectralCoeff K φ l ≠ 0} ≤ #(spectrumSet K x) :=
    Cardinal.mk_le_of_injective (f := fun a ↦ (⟨a.1, hmem_spec a⟩ : spectrumSet K x))
      (fun a b h ↦ by cases a; cases b; cases h; rfl)
  exact hle.trans_lt (card_spectrumSet_lt K x)

/-- Map $x = (\rho, \varphi) \in Y$ to the truncated spectral pair
$(f_\varphi|_{[\lambda(e^{-\rho}), \lambda_0]},\, \lambda(e^{-\rho})) \in \mathcal{F}_M$
(`main.tex:509–513`). -/
noncomputable def toAsymptoticFunctionData {ε : K}
    (hε_inf : 0 < ArchimedeanClass.mk ε) (x : HyperbolicFiniteGalaxy K ε) :
    AsymptoticFunctionData K ε :=
  let h := heightOfClass_archClassOf_starExp_neg K hε_inf x.1.2 x.2
  { lowerClass := archClassOf (NonstandardRealExt.starExp (-x.1.1.1))
    bot_lt_lowerClass := h.1
    lowerClass_le_one := h.2.1
    finite_height := h.2.2.1
    leadingAngle := circleStdPart K x.1.1.2
    coeff := fun l ↦
      if archClassOf (NonstandardRealExt.starExp (-x.1.1.1)) ≤ l then
        circleSpectralCoeff K x.1.1.2 l
      else 0
    coeff_eq_zero_of_lt := fun l hlt ↦ ite_eq_right (not_le.mpr hlt)
    coeff_eq_zero_of_ge := fun l hge ↦ by
      split_ifs with hlo
      · exact circleSpectralCoeff_eq_zero_of_ge K hge
      · rfl
    support_wellFounded := by
      refine Subrelation.wf (r := InvImage
          (fun a b : {l : ArchClassGroup K // circleSpectralCoeff K x.1.1.2 l ≠ 0} ↦ b.1 < a.1)
          (fun a ↦ ⟨a.1, fun h0 ↦ a.2 (by dsimp; split_ifs <;> simp [h0])⟩))
        (by intro a b hab; exact hab)
        (InvImage.wf _ (wellFounded_circleSpectralCoeff K x.1.1.2))
    card_support_lt := by
      have hle :
          #{l : ArchClassGroup K //
            (if archClassOf (NonstandardRealExt.starExp (-x.1.1.1)) ≤ l then
              circleSpectralCoeff K x.1.1.2 l
            else 0) ≠ 0} ≤
          #{l : ArchClassGroup K // circleSpectralCoeff K x.1.1.2 l ≠ 0} :=
        Cardinal.mk_le_of_injective
          (f := fun a ↦ ⟨a.1, fun h0 ↦ a.2 (by dsimp; split_ifs <;> simp [h0])⟩)
          (fun a b h ↦ by cases a; cases b; cases h; rfl)
      exact hle.trans_lt (card_circleSpectralCoeff_lt K x.1.1.2) }

omit [NonstandardRealExt K] in
private theorem archClassOf_mul_of_mk_eq_zero {q a : K} (hq : ArchimedeanClass.mk q = 0) :
    archClassOf (q * a) = archClassOf a := by
  apply OrderDual.ofDual.injective
  change ArchimedeanClass.mk (q * a) = ArchimedeanClass.mk a
  apply le_antisymm
  · obtain ⟨n, hn⟩ := ArchimedeanClass.mk_le_mk.mp
      (hq.le.trans (ArchimedeanClass.mk_one (R := K)).symm.le)
    rw [abs_one, _root_.nsmul_eq_mul] at hn
    refine ArchimedeanClass.mk_le_mk.mpr ⟨n, ?_⟩
    rw [abs_mul, _root_.nsmul_eq_mul, ← mul_assoc]
    calc
      |a| = 1 * |a| := (one_mul _).symm
      _ ≤ ((n : K) * |q|) * |a| := mul_le_mul_of_nonneg_right hn (abs_nonneg _)
  · obtain ⟨n, hn⟩ := ArchimedeanClass.mk_le_mk.mp
      ((ArchimedeanClass.mk_one (R := K)).le.trans hq.ge)
    rw [abs_one, _root_.nsmul_eq_mul, mul_one] at hn
    refine ArchimedeanClass.mk_le_mk.mpr ⟨n, ?_⟩
    rw [abs_mul, _root_.nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)

omit [NonstandardRealExt K] in
private theorem archClassOf_sub_of_lt {x y : K} (h : archClassOf x < archClassOf y) :
    archClassOf (x - y) = archClassOf y := by
  have hy : y ≠ 0 := by
    intro hy0
    rw [hy0, archClassOf_eq_bot_iff.mpr rfl] at h
    exact not_lt_of_ge bot_le h
  have hly : archClassOf y ≠ ⊥ := mt archClassOf_eq_bot_iff.mp hy
  have hrep0 : archRep K (archClassOf y) ≠ 0 := archRep_ne_zero_of_ne_bot hly
  have hmk_y : ArchimedeanClass.mk (y / archRep K (archClassOf y)) = 0 :=
    mk_div_archRep_eq_zero hy
  have hmk_rep : ArchimedeanClass.mk (archRep K (archClassOf y)) = ArchimedeanClass.mk y :=
    congrArg OrderDual.ofDual (archClassOf_archRep_of_ne_bot hly)
  have hquot_x_pos : 0 < ArchimedeanClass.mk (x / archRep K (archClassOf y)) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hlt_mk : ArchimedeanClass.mk (archRep K (archClassOf y)) < ArchimedeanClass.mk x :=
        hmk_rep.trans_lt h
      rw [lt_iff_not_ge, ArchimedeanClass.mk_le_mk] at hlt_mk
      rw [lt_iff_not_ge, ← ArchimedeanClass.mk_one (R := K), ArchimedeanClass.mk_le_mk]
      rintro ⟨n, hn⟩
      apply hlt_mk
      refine ⟨n, ?_⟩
      rw [abs_one, abs_div, _root_.nsmul_eq_mul, mul_div_assoc',
        le_div_iff₀ (abs_pos.mpr hrep0), one_mul] at hn
      simpa [_root_.nsmul_eq_mul] using hn
  have hquot_mk0 : ArchimedeanClass.mk ((x - y) / archRep K (archClassOf y)) = 0 := by
    apply le_antisymm
    · have hsub_eq : y / archRep K (archClassOf y) =
          x / archRep K (archClassOf y) - (x - y) / archRep K (archClassOf y) := by ring
      have hmin := min_le_mk_sub
        (x / archRep K (archClassOf y)) ((x - y) / archRep K (archClassOf y))
      rw [← hsub_eq, hmk_y, min_le_iff] at hmin
      exact hmin.resolve_left (not_le_of_gt hquot_x_pos)
    · rw [sub_div]
      exact le_trans (le_min hquot_x_pos.le hmk_y.ge) (min_le_mk_sub _ _)
  have hfac : x - y = ((x - y) / archRep K (archClassOf y)) * archRep K (archClassOf y) :=
    (div_mul_cancel₀ _ hrep0).symm
  rw [hfac, archClassOf_mul_of_mk_eq_zero K hquot_mk0]
  exact archClassOf_archRep_of_ne_bot hly

/-- First differing class lemma (`main.tex:520–535`): for distinct $u, v \in K$,
$\tilde{\lambda} = \lambda(u - v)$ is the maximum class in $\Lambda$ where $f_u(\lambda) \ne
f_v(\lambda)$. -/
theorem first_differing_class_spec {u v : K} (huv : u ≠ v) :
    let ldiff := archClassOf (u - v)
    ⊥ < ldiff ∧
      spectralCoeff K u ldiff ≠ spectralCoeff K v ldiff ∧
      ∀ l, ldiff < l → spectralCoeff K u l = spectralCoeff K v l := by
  classical
  intro ldiff
  have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hldiff_bot : ⊥ < ldiff := bot_lt_iff_ne_bot.mpr (mt archClassOf_eq_bot_iff.mp hne)
  let D := {α : Ordinal.{u} |
    ¬ (classSeq K α u = classSeq K α v ∧ coeffSeq K α u = coeffSeq K α v)}
  have hD_ne : D.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ α : Ordinal.{u},
        classSeq K α u = classSeq K α v ∧ coeffSeq K α u = coeffSeq K α v := by
      intro α
      by_contra hnot
      have : α ∈ D := hnot
      rw [hemp] at this
      exact this
    exact huv (decomposition_unique K hall)
  let α : Ordinal.{u} := sInf D
  have hα_mem : α ∈ D := csInf_mem hD_ne
  have hbefore : ∀ β < α,
      classSeq K β u = classSeq K β v ∧ coeffSeq K β u = coeffSeq K β v := by
    intro β hβ
    by_contra hnot
    exact hβ.not_ge (csInf_le' hnot)
  have hnonterm_before : ∀ β < α,
      remSeq K β u ≠ 0 ∧ remSeq K β v ≠ 0 ∧
      classSeq K β v = classSeq K β u ∧ coeffSeq K β v = coeffSeq K β u := by
    intro β hβ
    have hb := hbefore β hβ
    have hnu : remSeq K β u ≠ 0 := by
      intro hu0
      have hv0 : remSeq K β v = 0 :=
        archClassOf_eq_bot_iff.mp (hb.1.symm.trans (archClassOf_eq_bot_iff.mpr hu0))
      have hα_eq : classSeq K α u = classSeq K α v ∧ coeffSeq K α u = coeffSeq K α v := by
        have huα := remSeq_eq_zero_of_le K hβ.le hu0
        have hvα := remSeq_eq_zero_of_le K hβ.le hv0
        have hcl : classSeq K α u = classSeq K α v := by
          rw [classSeq_def, classSeq_def, huα, hvα]
        have hcf : coeffSeq K α u = coeffSeq K α v := by
          rw [coeffSeq_def, coeffSeq_def, huα, hvα, hcl]
        exact ⟨hcl, hcf⟩
      exact hα_mem hα_eq
    have hnv : remSeq K β v ≠ 0 := by
      intro hv0
      exact hnu (archClassOf_eq_bot_iff.mp (hb.1.trans (archClassOf_eq_bot_iff.mpr hv0)))
    exact ⟨hnu, hnv, hb.1.symm, hb.2.symm⟩
  have hs_eq : partialSumSeq K α u = partialSumSeq K α v :=
    partialSumSeq_eq_of_agree K hnonterm_before
  have hrem_diff : u - v = remSeq K α u - remSeq K α v := by
    rw [remSeq_def, remSeq_def, hs_eq]; ring
  have habove_α : ∀ (w : K) (l : ArchClassGroup K), classSeq K α w < l →
      spectralCoeff K w l =
        if h : ∃ β < α, classSeq K β w = l then coeffSeq K (Classical.choose h) w else 0 := by
    intro w l hl
    by_cases hex_α : ∃ β < α, classSeq K β w = l
    · rw [dite_eq_left hex_α]
      have hspec := Classical.choose_spec hex_α
      have hβ_lt_len : Classical.choose hex_α < decompositionLength K w := by
        by_contra hnot
        have h0 := remSeq_eq_zero_of_le K (not_lt.mp hnot) (remSeq_decompositionLength K w)
        have hbot : l = ⊥ :=
          hspec.2.symm.trans (archClassOf_eq_bot_iff.mpr h0)
        rw [hbot] at hl
        exact not_lt_of_ge bot_le hl
      exact (congrArg (spectralCoeff K w) hspec.2).symm.trans
        (spectralCoeff_apply_of_lt K hβ_lt_len)
    · rw [dite_eq_right hex_α]
      apply spectralCoeff_eq_zero_of_notMem K
      rintro ⟨⟨γ, hγ⟩, hcl⟩
      dsimp only at hcl
      rcases lt_trichotomy γ α with hlt | rfl | hgt
      · exact hex_α ⟨γ, hlt, hcl⟩
      · rw [hcl] at hl; exact lt_irrefl _ hl
      · have hanti := classSeq_strictAnti K hgt (remSeq_ne_zero_of_lt_decompositionLength K hγ)
        rw [hcl] at hanti
        exact hl.asymm hanti
  have hagree_above : ∀ (l₁ l₂ : ArchClassGroup K),
      classSeq K α u ≤ l₁ → classSeq K α v ≤ l₂ →
      ∀ l, max l₁ l₂ < l → spectralCoeff K u l = spectralCoeff K v l := by
    intro l₁ l₂ hl₁ hl₂ l hl
    rw [habove_α u l (lt_of_le_of_lt (hl₁.trans (le_max_left _ _)) hl),
      habove_α v l (lt_of_le_of_lt (hl₂.trans (le_max_right _ _)) hl)]
    have hex_iff : (∃ β < α, classSeq K β u = l) ↔ (∃ β < α, classSeq K β v = l) := by
      constructor
      · rintro ⟨β, hβ, rfl⟩; exact ⟨β, hβ, (hbefore β hβ).1.symm⟩
      · rintro ⟨β, hβ, rfl⟩; exact ⟨β, hβ, (hbefore β hβ).1⟩
    split_ifs with h1 h2 h2
    · have hspec1 := Classical.choose_spec h1
      have hspec2 := Classical.choose_spec h2
      have hβ_eq : Classical.choose h1 = Classical.choose h2 := by
        rcases lt_trichotomy (Classical.choose h1) (Classical.choose h2) with hlt | heq | hgt
        · have hanti := classSeq_strictAnti K hlt (hnonterm_before _ hspec2.1).1
          have heq_l : classSeq K (Classical.choose h1) u = classSeq K (Classical.choose h2) u :=
            hspec1.2.trans (hspec2.2.symm.trans (hbefore _ hspec2.1).1.symm)
          exact absurd heq_l hanti.ne'
        · exact heq
        · have hanti := classSeq_strictAnti K hgt (hnonterm_before _ hspec1.1).1
          have heq_l : classSeq K (Classical.choose h2) u = classSeq K (Classical.choose h1) u :=
            (hbefore _ hspec2.1).1.trans (hspec2.2.trans hspec1.2.symm)
          exact absurd heq_l hanti.ne'
      rw [hβ_eq]
      exact (hbefore _ hspec2.1).2
    · exact absurd (hex_iff.mp h1) h2
    · exact absurd (hex_iff.mpr h2) h1
    · rfl
  rcases lt_trichotomy (classSeq K α u) (classSeq K α v) with hlt_uv | heq_uv | hgt_uv
  · have hnv : remSeq K α v ≠ 0 := by
      intro hv0
      have hbot : classSeq K α v = ⊥ := archClassOf_eq_bot_iff.mpr hv0
      rw [hbot] at hlt_uv
      exact not_lt_of_ge bot_le hlt_uv
    have hldiff_eq : ldiff = classSeq K α v := by
      dsimp [ldiff]; rw [hrem_diff]
      exact archClassOf_sub_of_lt K hlt_uv
    refine ⟨hldiff_bot, ?_, ?_⟩
    · rw [hldiff_eq]
      have hαv : α < decompositionLength K v := by
        by_contra hnot
        exact hnv (remSeq_eq_zero_of_le K (not_lt.mp hnot) (remSeq_decompositionLength K v))
      rw [spectralCoeff_apply_of_lt K hαv]
      have hcv_ne : coeffSeq K α v ≠ 0 := (step_coeff_ne_zero_and_class_lt (K := K) hnv).1
      have hfu_zero : spectralCoeff K u (classSeq K α v) = 0 := by
        apply spectralCoeff_eq_zero_of_notMem K
        rintro ⟨⟨γ, hγ⟩, hcl⟩
        dsimp only at hcl
        rcases lt_trichotomy γ α with hlt | rfl | hgt
        · rw [(hbefore γ hlt).1] at hcl
          exact (classSeq_strictAnti K hlt hnv).ne' hcl
        · exact hlt_uv.ne hcl
        · have hanti := classSeq_strictAnti K hgt (remSeq_ne_zero_of_lt_decompositionLength K hγ)
          rw [hcl] at hanti
          exact hlt_uv.asymm hanti
      rw [hfu_zero]
      exact hcv_ne.symm
    · intro l hl
      rw [hldiff_eq] at hl
      exact hagree_above (classSeq K α u) (classSeq K α v) le_rfl le_rfl l
        (by rwa [max_eq_right hlt_uv.le])
  · have hcoeff_ne : coeffSeq K α u ≠ coeffSeq K α v := fun hc ↦ hα_mem ⟨heq_uv, hc⟩
    have hnu : remSeq K α u ≠ 0 := by
      intro hu0
      have hv0 : remSeq K α v = 0 :=
        archClassOf_eq_bot_iff.mp (heq_uv.symm.trans (archClassOf_eq_bot_iff.mpr hu0))
      apply hcoeff_ne
      rw [coeffSeq_def, coeffSeq_def, hu0, hv0, heq_uv]
    have hnv : remSeq K α v ≠ 0 := fun hv0 ↦
      hnu (archClassOf_eq_bot_iff.mp (heq_uv.trans (archClassOf_eq_bot_iff.mpr hv0)))
    have hldiff_eq : ldiff = classSeq K α u := by
      dsimp [ldiff]; rw [hrem_diff]
      set l := classSeq K α u
      have hl : l ≠ ⊥ := mt archClassOf_eq_bot_iff.mp hnu
      have hrep0 : archRep K l ≠ 0 := archRep_ne_zero_of_ne_bot hl
      have hmk_u : ArchimedeanClass.mk (remSeq K α u / archRep K l) = 0 :=
        mk_div_archRep_eq_zero hnu
      have hmk_v : ArchimedeanClass.mk (remSeq K α v / archRep K l) = 0 := by
        have : classSeq K α v = l := heq_uv.symm
        rw [← this]; exact mk_div_archRep_eq_zero hnv
      have hsub_fin : 0 ≤ ArchimedeanClass.mk
          (remSeq K α u / archRep K l - remSeq K α v / archRep K l) :=
        le_trans (le_min hmk_u.ge hmk_v.ge) (min_le_mk_sub _ _)
      have hst_sub : stdPart (remSeq K α u / archRep K l - remSeq K α v / archRep K l) =
          coeffSeq K α u - coeffSeq K α v := by
        rw [stdPart_sub hmk_u.ge hmk_v.ge]
        change stdPart (remSeq K α u / archRep K l) - stdPart (remSeq K α v / archRep K l) =
          stdPart (remSeq K α u / archRep K (classSeq K α u)) -
            stdPart (remSeq K α v / archRep K (classSeq K α v))
        rw [← heq_uv]
      have hquot_mk0 : ArchimedeanClass.mk
          ((remSeq K α u - remSeq K α v) / archRep K l) = 0 := by
        rw [sub_div]
        by_contra hne0
        exact sub_ne_zero.mpr hcoeff_ne (hst_sub ▸ stdPart_eq_zero.mpr hne0)
      have hfac : remSeq K α u - remSeq K α v =
          ((remSeq K α u - remSeq K α v) / archRep K l) * archRep K l :=
        (div_mul_cancel₀ _ hrep0).symm
      rw [hfac, archClassOf_mul_of_mk_eq_zero K hquot_mk0]
      exact archClassOf_archRep_of_ne_bot hl
    refine ⟨hldiff_bot, ?_, ?_⟩
    · have hαu : α < decompositionLength K u := by
        by_contra hnot
        exact hnu (remSeq_eq_zero_of_le K (not_lt.mp hnot) (remSeq_decompositionLength K u))
      have hαv : α < decompositionLength K v := by
        by_contra hnot
        exact hnv (remSeq_eq_zero_of_le K (not_lt.mp hnot) (remSeq_decompositionLength K v))
      rw [hldiff_eq, spectralCoeff_apply_of_lt K hαu, heq_uv, spectralCoeff_apply_of_lt K hαv]
      exact hcoeff_ne
    · intro l hl
      rw [hldiff_eq] at hl
      exact hagree_above (classSeq K α u) (classSeq K α v) le_rfl le_rfl l
        (by rwa [← heq_uv, max_self])
  · have hnu : remSeq K α u ≠ 0 := by
      intro hu0
      have hbot : classSeq K α u = ⊥ := archClassOf_eq_bot_iff.mpr hu0
      rw [hbot] at hgt_uv
      exact not_lt_of_ge bot_le hgt_uv
    have hldiff_eq : ldiff = classSeq K α u := by
      dsimp [ldiff]; rw [hrem_diff]
      have hneg : archClassOf (remSeq K α v - remSeq K α u) = classSeq K α u :=
        archClassOf_sub_of_lt K hgt_uv
      have habs_eq : archClassOf (remSeq K α u - remSeq K α v) =
          archClassOf (remSeq K α v - remSeq K α u) := by
        apply OrderDual.ofDual.injective
        change ArchimedeanClass.mk (remSeq K α u - remSeq K α v) =
          ArchimedeanClass.mk (remSeq K α v - remSeq K α u)
        rw [← neg_sub (remSeq K α v), mk_neg]
      exact habs_eq.trans hneg
    refine ⟨hldiff_bot, ?_, ?_⟩
    · rw [hldiff_eq]
      have hαu : α < decompositionLength K u := by
        by_contra hnot
        exact hnu (remSeq_eq_zero_of_le K (not_lt.mp hnot) (remSeq_decompositionLength K u))
      rw [spectralCoeff_apply_of_lt K hαu]
      have hcu_ne : coeffSeq K α u ≠ 0 := (step_coeff_ne_zero_and_class_lt (K := K) hnu).1
      have hfv_zero : spectralCoeff K v (classSeq K α u) = 0 := by
        apply spectralCoeff_eq_zero_of_notMem K
        rintro ⟨⟨γ, hγ⟩, hcl⟩
        dsimp only at hcl
        rcases lt_trichotomy γ α with hlt | rfl | hgt
        · rw [← (hbefore γ hlt).1] at hcl
          exact (classSeq_strictAnti K hlt hnu).ne' hcl
        · exact hgt_uv.ne hcl
        · have hanti := classSeq_strictAnti K hgt (remSeq_ne_zero_of_lt_decompositionLength K hγ)
          rw [hcl] at hanti
          exact hgt_uv.asymm hanti
      rw [hfv_zero]
      exact hcu_ne
    · intro l hl
      rw [hldiff_eq] at hl
      exact hagree_above (classSeq K α u) (classSeq K α v) le_rfl le_rfl l
        (by rwa [max_eq_left hgt_uv.le])

private theorem lowerClass_lt_of_heightOfClass_lt {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (f : AsymptoticFunctionData K ε)
    {l : ArchClassGroup K} (hl_bot : ⊥ < l)
    (hfin : 0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |archRep K l|))
    (hlt : heightOfClass K ε l < heightOfClass K ε f.lowerClass) :
    f.lowerClass < l := by
  by_contra hnot
  push Not at hnot
  exact hlt.not_ge
    (heightOfClass_antitone K hε_pos hε_inf hl_bot hnot f.lowerClass_le_one hfin)

omit [NonstandardRealExt K] in
private theorem stdPart_mul_abs_sub_eq_abs_sub {ε ρ₁ ρ₂ : K} (hε_pos : 0 < ε)
    (hρ₁ : 0 ≤ ArchimedeanClass.mk (ε * ρ₁)) (hρ₂ : 0 ≤ ArchimedeanClass.mk (ε * ρ₂)) :
    stdPart (ε * |ρ₁ - ρ₂|) = |stdPart (ε * ρ₁) - stdPart (ε * ρ₂)| := by
  rcases le_total ρ₁ ρ₂ with hle | hge
  · have h1 : ε * |ρ₁ - ρ₂| = ε * ρ₂ - ε * ρ₁ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    have h2 : stdPart (ε * ρ₁) ≤ stdPart (ε * ρ₂) :=
      stdPart_monotoneOn hρ₁ hρ₂ (mul_le_mul_of_nonneg_left hle hε_pos.le)
    rw [h1, stdPart_sub hρ₂ hρ₁, abs_of_nonpos (sub_nonpos.mpr h2), neg_sub]
  · have h1 : ε * |ρ₁ - ρ₂| = ε * ρ₁ - ε * ρ₂ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]; ring
    have h2 : stdPart (ε * ρ₂) ≤ stdPart (ε * ρ₁) :=
      stdPart_monotoneOn hρ₂ hρ₁ (mul_le_mul_of_nonneg_left hge hε_pos.le)
    rw [h1, stdPart_sub hρ₁ hρ₂, abs_of_nonneg (sub_nonneg.mpr h2)]

/-- Equation `(4.7)` (`main.tex:512`): for any $x_1, x_2 \in Y$, the rescaled hyperbolic
asymptotic distance $\mathrm{st}\,d_\varepsilon(x_1, x_2)$ equals the tree pseudometric
$\delta((f_{\varphi_1}, \lambda_1), (f_{\varphi_2}, \lambda_2))$. -/
theorem theorem_4_1_dist_eq {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (x₁ x₂ : HyperbolicFiniteGalaxy K ε) :
    hyperbolicAsympDist K ε x₁.1 x₂.1 =
      treePseudoDist K ε
        (toAsymptoticFunctionData K hε_inf x₁)
        (toAsymptoticFunctionData K hε_inf x₂) := by
  set f₁ := toAsymptoticFunctionData K hε_inf x₁
  set f₂ := toAsymptoticFunctionData K hε_inf x₂
  have h1 := heightOfClass_archClassOf_starExp_neg K hε_inf x₁.1.2 x₁.2
  have h2 := heightOfClass_archClassOf_starExp_neg K hε_inf x₂.1.2 x₂.2
  have hg₁ : heightOfClass K ε f₁.lowerClass = stdPart (ε * x₁.1.1.1) := h1.2.2.2
  have hg₂ : heightOfClass K ε f₂.lowerClass = stdPart (ε * x₂.1.1.1) := h2.2.2.2
  have hg₁_nn : 0 ≤ heightOfClass K ε f₁.lowerClass :=
    heightOfClass_nonneg K hε_pos hε_inf f₁.bot_lt_lowerClass f₁.lowerClass_le_one
  have hg₂_nn : 0 ≤ heightOfClass K ε f₂.lowerClass :=
    heightOfClass_nonneg K hε_pos hε_inf f₂.bot_lt_lowerClass f₂.lowerClass_le_one
  by_cases hc : f₁.leadingAngle ≠ f₂.leadingAngle
  · have hbr0 : treeBranchHeight K ε f₁ f₂ = 0 := by
      rw [treeBranchHeight_def, ite_eq_left hc]
    have hrhs : treePseudoDist K ε f₁ f₂ =
        stdPart (ε * x₁.1.1.1) + stdPart (ε * x₂.1.1.1) := by
      rw [treePseudoDist_def, hbr0, hg₁, hg₂]; ring
    rw [hrhs]
    let r₁ := stdPart (circleLift K x₁.1.1.2)
    let r₂ := stdPart (circleLift K x₂.1.1.2)
    let r := r₁ - r₂
    have hr₁_nn : 0 ≤ r₁ := stdPart_nonneg (circleLift_mem_Ico K x₁.1.1.2).1
    have hr₂_nn : 0 ≤ r₂ := stdPart_nonneg (circleLift_mem_Ico K x₂.1.1.2).1
    have hr₁_le : r₁ ≤ 2 * Real.pi := by
      have hle := stdPart_monotoneOn (circleLift_finite K x₁.1.1.2)
        (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)
        (circleLift_mem_Ico K x₁.1.1.2).2.le
      rwa [NonstandardRealExt.stdPart_toReal] at hle
    have hr₂_le : r₂ ≤ 2 * Real.pi := by
      have hle := stdPart_monotoneOn (circleLift_finite K x₂.1.1.2)
        (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)
        (circleLift_mem_Ico K x₂.1.1.2).2.le
      rwa [NonstandardRealExt.stdPart_toReal] at hle
    have hr_ne_zero : (r : AddCircle (2 * Real.pi)) ≠ 0 := by
      intro h0
      apply hc
      change (r₁ : AddCircle (2 * Real.pi)) = (r₂ : AddCircle (2 * Real.pi))
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub]
      exact h0
    have hcos_lt : Real.cos r < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one r) fun h1 ↦ hr_ne_zero ?_
      by_cases hhi : r = 2 * Real.pi
      · rw [hhi]; exact AddCircle.coe_period (2 * Real.pi)
      · by_cases hlo : r = -(2 * Real.pi)
        · rw [hlo, QuotientAddGroup.mk_neg, AddCircle.coe_period (2 * Real.pi), neg_zero]
        · have hlt_hi : r < 2 * Real.pi := lt_of_le_of_ne (by linarith) hhi
          have hgt_lo : -(2 * Real.pi) < r := lt_of_le_of_ne (by linarith) (Ne.symm hlo)
          have hr0 : r = 0 :=
            (Real.cos_eq_one_iff_of_lt_of_lt hgt_lo hlt_hi).mp h1
          rw [hr0]; rfl
    set δ : ℝ := (1 - Real.cos r) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hdiff_fin : 0 ≤ ArchimedeanClass.mk
        (circleLift K x₁.1.1.2 - circleLift K x₂.1.1.2) :=
      le_trans (le_min (circleLift_finite K x₁.1.1.2) (circleLift_finite K x₂.1.1.2))
        (min_le_mk_sub _ _)
    have hst_diff : stdPart (circleLift K x₁.1.1.2 - circleLift K x₂.1.1.2) = r :=
      stdPart_sub (circleLift_finite K x₁.1.1.2) (circleLift_finite K x₂.1.1.2)
    have hinf_diff : 0 < ArchimedeanClass.mk
        (circleLift K x₁.1.1.2 - circleLift K x₂.1.1.2 - NonstandardRealExt.toReal r) := by
      rw [← hst_diff]
      exact NonstandardRealExt.archimedeanClassMk_sub_toReal_stdPart_pos hdiff_fin
    have habs_diff : |circleLift K x₁.1.1.2 - circleLift K x₂.1.1.2 -
        NonstandardRealExt.toReal r| ≤ NonstandardRealExt.toReal δ := by
      have hlt : archClassOf
          (circleLift K x₁.1.1.2 - circleLift K x₂.1.1.2 - NonstandardRealExt.toReal r) <
          archClassOf (NonstandardRealExt.toReal δ) := by
        rw [archClassOf_lt_iff, NonstandardRealExt.archimedeanClassMk_toReal hδ_pos.ne']
        exact hinf_diff
      have hlt_abs := abs_lt_of_archClassOf_lt hlt
      have hδ_nn : (0 : K) ≤ NonstandardRealExt.toReal δ := by
        rw [← map_zero NonstandardRealExt.toReal]
        exact NonstandardRealExt.toReal.monotone' hδ_pos.le
      rw [abs_of_nonneg hδ_nn] at hlt_abs
      exact hlt_abs.le
    have hcos_close :
        |NonstandardRealExt.starCos (circleLift K x₁.1.1.2 - circleLift K x₂.1.1.2) -
          NonstandardRealExt.toReal (Real.cos r)| ≤ NonstandardRealExt.toReal δ := by
      rw [← NonstandardRealExt.starCos_toReal]
      exact (NonstandardRealExt.starCos_sub_starCos_le _ _).trans habs_diff
    have hβ_lb : NonstandardRealExt.toReal δ ≤
        1 - NonstandardRealExt.starCos (circleLift K x₁.1.1.2 - circleLift K x₂.1.1.2) := by
      have h1 := (abs_le.mp hcos_close).2
      have h2 : (1 : K) - NonstandardRealExt.toReal (Real.cos r) =
          NonstandardRealExt.toReal (2 * δ) := by
        have h2δ : 2 * δ = 1 - Real.cos r := by dsimp [δ]; ring
        rw [h2δ, map_sub, map_one]
      have h3 : NonstandardRealExt.toReal (K := K) (2 * δ) =
          NonstandardRealExt.toReal δ + NonstandardRealExt.toReal δ := by
        rw [two_mul, map_add]
      linarith
    have hδ_pos_K : (0 : K) < NonstandardRealExt.toReal δ := by
      rw [← map_zero NonstandardRealExt.toReal]
      exact NonstandardRealExt.toReal.monotone'.strictMono_of_injective
        NonstandardRealExt.toReal.injective hδ_pos
    have harg_lb : NonstandardRealExt.toReal δ *
        NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1) ≤
        hyperbolicStarDistArg K x₁.1 x₂.1 := by
      rw [hyperbolicStarDistArg_def]
      have h1 := mul_le_mul_of_nonneg_right hβ_lb
        (NonstandardRealExt.starExp_pos (x₁.1.1.1 + x₂.1.1.1)).le
      linarith [NonstandardRealExt.starExp_pos |x₁.1.1.1 - x₂.1.1.1|]
    have harg_ub : hyperbolicStarDistArg K x₁.1 x₂.1 ≤
        NonstandardRealExt.starExp (NonstandardRealExt.toReal 2) *
          NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1) := by
      have habs_le : |x₁.1.1.1 - x₂.1.1.1| ≤ x₁.1.1.1 + x₂.1.1.1 := by
        rw [abs_le]; constructor <;> linarith [x₁.1.2, x₂.1.2]
      have h1 : NonstandardRealExt.starExp |x₁.1.1.1 - x₂.1.1.1| ≤
          NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1) :=
        NonstandardRealExt.starExp_strictMono.monotone habs_le
      have hcos_lb := NonstandardRealExt.neg_one_le_starCos
        (circleLift K x₁.1.1.2 - circleLift K x₂.1.1.2)
      have h2' : (1 - NonstandardRealExt.starCos
          (circleLift K x₁.1.1.2 - circleLift K x₂.1.1.2)) *
          NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1) ≤
          2 * NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1) :=
        mul_le_mul_of_nonneg_right (by linarith) (NonstandardRealExt.starExp_pos _).le
      have h3 : (3 : K) ≤ NonstandardRealExt.starExp (NonstandardRealExt.toReal 2) := by
        rw [NonstandardRealExt.starExp_toReal]
        have hreal : (3 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ); linarith
        have h3_eq : (3 : K) = NonstandardRealExt.toReal (3 : ℝ) :=
          (map_ofNat NonstandardRealExt.toReal 3).symm
        rw [h3_eq]
        exact NonstandardRealExt.toReal.monotone' hreal
      calc
        hyperbolicStarDistArg K x₁.1 x₂.1
          ≤ 3 * NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1) := by
            rw [hyperbolicStarDistArg_def]; linarith
        _ ≤ NonstandardRealExt.starExp (NonstandardRealExt.toReal 2) *
              NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1) :=
            mul_le_mul_of_nonneg_right h3 (NonstandardRealExt.starExp_pos _).le
    have hlog_lb : ε * (x₁.1.1.1 + x₂.1.1.1) + ε * NonstandardRealExt.toReal (Real.log δ) ≤
        ε * NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1) := by
      have hprod_pos : 0 < NonstandardRealExt.toReal δ *
          NonstandardRealExt.starExp (x₁.1.1.1 + x₂.1.1.1) :=
        mul_pos hδ_pos_K (NonstandardRealExt.starExp_pos _)
      have hll := NonstandardRealExt.starLog_le_starLog hprod_pos harg_lb
      rw [NonstandardRealExt.starLog_mul hδ_pos_K (NonstandardRealExt.starExp_pos _),
        NonstandardRealExt.starLog_starExp, NonstandardRealExt.starLog_toReal] at hll
      have hmul := mul_le_mul_of_nonneg_left hll hε_pos.le
      linarith
    have hlog_ub : ε * NonstandardRealExt.starLog (hyperbolicStarDistArg K x₁.1 x₂.1) ≤
        ε * (x₁.1.1.1 + x₂.1.1.1) + ε * NonstandardRealExt.toReal 2 := by
      have harg_pos : 0 < hyperbolicStarDistArg K x₁.1 x₂.1 :=
        zero_lt_one.trans_le (one_le_hyperbolicStarDistArg K x₁.1 x₂.1)
      have hlu := NonstandardRealExt.starLog_le_starLog harg_pos harg_ub
      rw [NonstandardRealExt.starLog_mul (NonstandardRealExt.starExp_pos _)
        (NonstandardRealExt.starExp_pos _), NonstandardRealExt.starLog_starExp,
        NonstandardRealExt.starLog_starExp] at hlu
      have hmul := mul_le_mul_of_nonneg_left hlu hε_pos.le
      linarith
    have hsum_fin : 0 ≤ ArchimedeanClass.mk (ε * (x₁.1.1.1 + x₂.1.1.1)) := by
      rw [mul_add]; exact le_trans (le_min x₁.2 x₂.2) (min_le_mk_add _ _)
    have hfin_log_δ : 0 ≤ ArchimedeanClass.mk (ε * NonstandardRealExt.toReal (Real.log δ)) := by
      rw [mk_mul]
      exact add_nonneg hε_inf.le (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)
    have hfin_2 : 0 ≤ ArchimedeanClass.mk (ε * NonstandardRealExt.toReal 2) := by
      rw [mk_mul]
      exact add_nonneg hε_inf.le (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)
    have hzero_log_δ : stdPart (ε * NonstandardRealExt.toReal (Real.log δ)) = 0 := by
      refine stdPart_eq_zero.mpr ?_
      rw [mk_mul]
      exact (add_pos_of_pos_of_nonneg hε_inf
        (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)).ne'
    have hzero_2 : stdPart (ε * NonstandardRealExt.toReal 2) = 0 := by
      refine stdPart_eq_zero.mpr ?_
      rw [mk_mul]
      exact (add_pos_of_pos_of_nonneg hε_inf
        (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)).ne'
    have hst_lb : stdPart (ε * (x₁.1.1.1 + x₂.1.1.1)) ≤
        hyperbolicAsympDist K ε x₁.1 x₂.1 := by
      have hst := stdPart_monotoneOn
        (le_trans (le_min hsum_fin hfin_log_δ) (min_le_mk_add _ _))
        (finite_hyperbolicLogArg K hε_pos hε_inf x₁ x₂) hlog_lb
      rw [stdPart_add hsum_fin hfin_log_δ, hzero_log_δ, add_zero] at hst
      exact hst
    have hst_ub : hyperbolicAsympDist K ε x₁.1 x₂.1 ≤
        stdPart (ε * (x₁.1.1.1 + x₂.1.1.1)) := by
      have hst := stdPart_monotoneOn
        (finite_hyperbolicLogArg K hε_pos hε_inf x₁ x₂)
        (le_trans (le_min hsum_fin hfin_2) (min_le_mk_add _ _)) hlog_ub
      rw [stdPart_add hsum_fin hfin_2, hzero_2, add_zero] at hst
      exact hst
    have hst_sum : stdPart (ε * (x₁.1.1.1 + x₂.1.1.1)) =
        stdPart (ε * x₁.1.1.1) + stdPart (ε * x₂.1.1.1) := by
      rw [mul_add]; exact stdPart_add x₁.2 x₂.2
    exact (le_antisymm hst_ub hst_lb).trans hst_sum
  · push Not at hc
    have hsub_zero : ((stdPart (circleLift K x₁.1.1.2) -
        stdPart (circleLift K x₂.1.1.2) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      exact hc
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq_zero_iff _).mp hsub_zero)
    let Δ := circleInfinitesimalPart K x₁.1.1.2 - circleInfinitesimalPart K x₂.1.1.2
    have hangle_eq : circleLift K x₁.1.1.2 - circleLift K x₂.1.1.2 -
        (k : K) * NonstandardRealExt.toReal (2 * Real.pi) = Δ := by
      have hk_K : (k : K) * NonstandardRealExt.toReal (2 * Real.pi) =
          NonstandardRealExt.toReal (stdPart (circleLift K x₁.1.1.2)) -
            NonstandardRealExt.toReal (stdPart (circleLift K x₂.1.1.2)) := by
        simp only [← map_sub, ← hk, zsmul_eq_mul, map_mul, map_intCast]
      dsimp [Δ]
      rw [circleInfinitesimalPart_def, circleInfinitesimalPart_def]
      linarith
    have hcos_eq : NonstandardRealExt.starCos (circleLift K x₁.1.1.2 - circleLift K x₂.1.1.2) =
        NonstandardRealExt.starCos Δ := by
      rw [← hangle_eq, NonstandardRealExt.starCos_sub_two_pi_mul_int]
    rcases eq_or_ne Δ 0 with hΔ0 | hΔ_ne
    · have harg_eq : hyperbolicStarDistArg K x₁.1 x₂.1 =
          NonstandardRealExt.starExp |x₁.1.1.1 - x₂.1.1.1| := by
        rw [hyperbolicStarDistArg_def]
        rw [hcos_eq, hΔ0, NonstandardRealExt.starCos_zero, _root_.sub_self, zero_mul, add_zero]
      have hlhs : hyperbolicAsympDist K ε x₁.1 x₂.1 =
          |heightOfClass K ε f₁.lowerClass - heightOfClass K ε f₂.lowerClass| := by
        rw [hyperbolicAsympDist_def]
        rw [harg_eq, NonstandardRealExt.starLog_starExp, hg₁, hg₂]
        exact stdPart_mul_abs_sub_eq_abs_sub K hε_pos x₁.2 x₂.2
      have hbr_eq : treeBranchHeight K ε f₁ f₂ =
          min (heightOfClass K ε f₁.lowerClass) (heightOfClass K ε f₂.lowerClass) := by
        refine le_antisymm (treeBranchHeight_le_min K hε_pos hε_inf f₁ f₂) ?_
        rw [treeBranchHeight_def, ite_eq_right (not_not.mpr hc)]
        refine le_csSup ⟨min (heightOfClass K ε f₁.lowerClass) (heightOfClass K ε f₂.lowerClass),
          fun _ hh ↦ hh.2.1⟩ ?_
        refine ⟨le_min hg₁_nn hg₂_nn, le_rfl, fun l _ hfin hlt ↦ ?_⟩
        rcases eq_bot_or_bot_lt l with rfl | hb
        · exact (f₁.coeff_eq_zero_of_lt ⊥ f₁.bot_lt_lowerClass).trans
            (f₂.coeff_eq_zero_of_lt ⊥ f₂.bot_lt_lowerClass).symm
        · have hl₁ := lowerClass_lt_of_heightOfClass_lt K hε_pos hε_inf f₁ hb hfin
            (lt_of_lt_of_le hlt (min_le_left _ _))
          have hl₂ := lowerClass_lt_of_heightOfClass_lt K hε_pos hε_inf f₂ hb hfin
            (lt_of_lt_of_le hlt (min_le_right _ _))
          have hinf_eq : circleInfinitesimalPart K x₁.1.1.2 =
              circleInfinitesimalPart K x₂.1.1.2 := sub_eq_zero.mp hΔ0
          dsimp [f₁, f₂, toAsymptoticFunctionData] at hl₁ hl₂ ⊢
          rw [circleSpectralCoeff_def, circleSpectralCoeff_def]
          rw [ite_eq_left hl₁.le, ite_eq_left hl₂.le, hinf_eq]
      rw [hlhs, treePseudoDist_def, hbr_eq]
      rcases le_total (heightOfClass K ε f₁.lowerClass)
          (heightOfClass K ε f₂.lowerClass) with hle | hge
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hge)]; ring
    · have hΔ_inf : 0 < ArchimedeanClass.mk Δ :=
        lt_of_lt_of_le (lt_min (circleInfinitesimalPart_infinitesimal K x₁.1.1.2)
          (circleInfinitesimalPart_infinitesimal K x₂.1.1.2)) (min_le_mk_sub _ _)
      have hΔ_abs_le : |Δ| ≤ 1 := by
        have hlt : archClassOf Δ < archClassOne K := by
          rw [archClassOf_def, archClassOne_def, OrderDual.toDual_lt_toDual]
          exact hΔ_inf
        have hlt1 := abs_lt_of_archClassOf_lt hlt
        rw [abs_one] at hlt1
        exact hlt1.le
      have hβ_lb : |Δ| ^ 2 / 4 ≤ 1 - NonstandardRealExt.starCos Δ := by
        rcases le_total 0 Δ with hnn | hnp
        · rw [abs_of_nonneg hnn] at hΔ_abs_le ⊢
          exact NonstandardRealExt.quarter_sq_le_one_sub_starCos hnn hΔ_abs_le
        · rw [abs_of_nonpos hnp] at hΔ_abs_le ⊢
          rw [← NonstandardRealExt.starCos_neg Δ]
          exact NonstandardRealExt.quarter_sq_le_one_sub_starCos (neg_nonneg.mpr hnp) hΔ_abs_le
      have hβ_ub : 1 - NonstandardRealExt.starCos Δ ≤ |Δ| ^ 2 / 2 := by
        have h1 := NonstandardRealExt.one_sub_sq_div_two_le_starCos Δ
        rw [sq_abs]; linarith
      have hβ_pos : 0 < 1 - NonstandardRealExt.starCos Δ :=
        lt_of_lt_of_le (div_pos (sq_pos_of_pos (abs_pos.mpr hΔ_ne)) (by norm_num)) hβ_lb
      set Φ := -NonstandardRealExt.starLog (1 - NonstandardRealExt.starCos Δ)
      have hβ_exp : 1 - NonstandardRealExt.starCos (circleLift K x₁.1.1.2 - circleLift K x₂.1.1.2) =
          NonstandardRealExt.starExp (-Φ) := by
        dsimp [Φ]; rw [neg_neg, NonstandardRealExt.starExp_starLog hβ_pos, hcos_eq]
      rw [hyperbolicAsympDist_eq_max_of_one_sub_cos_eq K hε_pos hε_inf x₁ x₂ hβ_exp,
        stdPart_mul_abs_sub_eq_abs_sub K hε_pos x₁.2 x₂.2, ← hg₁, ← hg₂]
      have hΦ_lb : -2 * NonstandardRealExt.starLog |Δ| +
          NonstandardRealExt.toReal (Real.log 2) ≤ Φ := by
        have h1 := NonstandardRealExt.starLog_le_starLog hβ_pos hβ_ub
        have h2_pos : (0 : K) < 2 := by norm_num
        have hsq_pos : 0 < |Δ| ^ 2 := sq_pos_of_pos (abs_pos.mpr hΔ_ne)
        have hdiv : |Δ| ^ 2 / 2 = |Δ| ^ 2 * (2 : K)⁻¹ := div_eq_mul_inv _ _
        rw [hdiv, NonstandardRealExt.starLog_mul hsq_pos (inv_pos.mpr h2_pos),
          NonstandardRealExt.starLog_inv, sq,
          NonstandardRealExt.starLog_mul (abs_pos.mpr hΔ_ne) (abs_pos.mpr hΔ_ne)] at h1
        have h2_eq : (2 : K) = NonstandardRealExt.toReal (2 : ℝ) :=
          (map_ofNat NonstandardRealExt.toReal 2).symm
        rw [h2_eq, NonstandardRealExt.starLog_toReal] at h1
        dsimp [Φ]; linarith
      have hΦ_ub : Φ ≤ -2 * NonstandardRealExt.starLog |Δ| +
          NonstandardRealExt.toReal (Real.log 4) := by
        have h4_pos : (0 : K) < 4 := by norm_num
        have hsq_pos : 0 < |Δ| ^ 2 := sq_pos_of_pos (abs_pos.mpr hΔ_ne)
        have hdiv : |Δ| ^ 2 / 4 = |Δ| ^ 2 * (4 : K)⁻¹ := div_eq_mul_inv _ _
        have h1 := NonstandardRealExt.starLog_le_starLog
          (by rw [hdiv]; exact mul_pos hsq_pos (inv_pos.mpr h4_pos)) hβ_lb
        rw [hdiv, NonstandardRealExt.starLog_mul hsq_pos (inv_pos.mpr h4_pos),
          NonstandardRealExt.starLog_inv, sq,
          NonstandardRealExt.starLog_mul (abs_pos.mpr hΔ_ne) (abs_pos.mpr hΔ_ne)] at h1
        have h4_eq : (4 : K) = NonstandardRealExt.toReal (4 : ℝ) :=
          (map_ofNat NonstandardRealExt.toReal 4).symm
        rw [h4_eq, NonstandardRealExt.starLog_toReal] at h1
        dsimp [Φ]; linarith
      have hspec := first_differing_class_spec K
        (u := circleInfinitesimalPart K x₁.1.1.2)
        (v := circleInfinitesimalPart K x₂.1.1.2) (sub_ne_zero.mp hΔ_ne)
      set ldiff := archClassOf Δ
      have hldiff_lt_one : ldiff < archClassOne K := by
        change OrderDual.toDual (ArchimedeanClass.mk Δ) < OrderDual.toDual 0
        exact OrderDual.toDual_lt_toDual.mpr hΔ_inf
      by_cases hΔ_fin : 0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |Δ|)
      · obtain ⟨hrep_fin, hh_eq⟩ := heightOfClass_archClassOf_eq K hε_inf hΔ_ne hΔ_fin
        set hΔ := heightOfClass K ε ldiff
        have hhΔ_nn : 0 ≤ hΔ :=
          heightOfClass_nonneg K hε_pos hε_inf hspec.1 hldiff_lt_one.le
        have hΦ_fin : 0 ≤ ArchimedeanClass.mk (ε * Φ) := by
          have h2Δ_fin : 0 ≤ ArchimedeanClass.mk (2 * (-ε * NonstandardRealExt.starLog |Δ|)) := by
            have h2_eq : (2 : K) = NonstandardRealExt.toReal (2 : ℝ) :=
              (map_ofNat NonstandardRealExt.toReal 2).symm
            rw [h2_eq, mk_mul]
            exact add_nonneg (NonstandardRealExt.archimedeanClassMk_toReal_nonneg 2) hΔ_fin
          have hlog2_fin :
              0 ≤ ArchimedeanClass.mk (ε * NonstandardRealExt.toReal (Real.log 2)) := by
            rw [mk_mul]
            exact add_nonneg hε_inf.le (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)
          have hlog4_fin :
              0 ≤ ArchimedeanClass.mk (ε * NonstandardRealExt.toReal (Real.log 4)) := by
            rw [mk_mul]
            exact add_nonneg hε_inf.le (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)
          have hlo : 2 * (-ε * NonstandardRealExt.starLog |Δ|) +
              ε * NonstandardRealExt.toReal (Real.log 2) ≤ ε * Φ := by
            have := mul_le_mul_of_nonneg_left hΦ_lb hε_pos.le; linarith
          have hhi : ε * Φ ≤ 2 * (-ε * NonstandardRealExt.starLog |Δ|) +
              ε * NonstandardRealExt.toReal (Real.log 4) := by
            have := mul_le_mul_of_nonneg_left hΦ_ub hε_pos.le; linarith
          have hlo_fin : 0 ≤ ArchimedeanClass.mk (2 * (-ε * NonstandardRealExt.starLog |Δ|) +
              ε * NonstandardRealExt.toReal (Real.log 2)) :=
            le_trans (le_min h2Δ_fin hlog2_fin) (min_le_mk_add _ _)
          have hhi_fin : 0 ≤ ArchimedeanClass.mk (2 * (-ε * NonstandardRealExt.starLog |Δ|) +
              ε * NonstandardRealExt.toReal (Real.log 4)) :=
            le_trans (le_min h2Δ_fin hlog4_fin) (min_le_mk_add _ _)
          by_cases hΦ_nn : 0 ≤ ε * Φ
          · exact hhi_fin.trans (mk_antitoneOn hΦ_nn (hΦ_nn.trans hhi) hhi)
          · push Not at hΦ_nn
            rw [← mk_neg] at hlo_fin ⊢
            exact hlo_fin.trans (mk_antitoneOn (neg_nonneg.mpr hΦ_nn.le)
              (neg_nonneg.mpr (hlo.trans hΦ_nn.le)) (neg_le_neg hlo))
        have hst_Φ : stdPart (ε * Φ) = 2 * hΔ := by
          have h2_eq : (2 : K) = NonstandardRealExt.toReal (2 : ℝ) :=
            (map_ofNat NonstandardRealExt.toReal 2).symm
          have h2Δ_fin : 0 ≤ ArchimedeanClass.mk (2 * (-ε * NonstandardRealExt.starLog |Δ|)) := by
            rw [h2_eq, mk_mul]
            exact add_nonneg (NonstandardRealExt.archimedeanClassMk_toReal_nonneg 2) hΔ_fin
          have hst_2Δ : stdPart (2 * (-ε * NonstandardRealExt.starLog |Δ|)) = 2 * hΔ := by
            rw [h2_eq, stdPart_mul (NonstandardRealExt.archimedeanClassMk_toReal_nonneg 2) hΔ_fin,
              NonstandardRealExt.stdPart_toReal, ← hh_eq]
          have hlog2_fin :
              0 ≤ ArchimedeanClass.mk (ε * NonstandardRealExt.toReal (Real.log 2)) := by
            rw [mk_mul]
            exact add_nonneg hε_inf.le (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)
          have hlog4_fin :
              0 ≤ ArchimedeanClass.mk (ε * NonstandardRealExt.toReal (Real.log 4)) := by
            rw [mk_mul]
            exact add_nonneg hε_inf.le (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)
          have hzero_log2 : stdPart (ε * NonstandardRealExt.toReal (Real.log 2)) = 0 := by
            refine stdPart_eq_zero.mpr ?_
            rw [mk_mul]; exact (add_pos_of_pos_of_nonneg hε_inf
              (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)).ne'
          have hzero_log4 : stdPart (ε * NonstandardRealExt.toReal (Real.log 4)) = 0 := by
            refine stdPart_eq_zero.mpr ?_
            rw [mk_mul]; exact (add_pos_of_pos_of_nonneg hε_inf
              (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)).ne'
          have h1 := stdPart_monotoneOn
            (le_trans (le_min h2Δ_fin hlog2_fin) (min_le_mk_add _ _)) hΦ_fin
            (by have := mul_le_mul_of_nonneg_left hΦ_lb hε_pos.le; linarith)
          have h2 := stdPart_monotoneOn hΦ_fin
            (le_trans (le_min h2Δ_fin hlog4_fin) (min_le_mk_add _ _))
            (by have := mul_le_mul_of_nonneg_left hΦ_ub hε_pos.le; linarith)
          rw [stdPart_add h2Δ_fin hlog2_fin, hst_2Δ, hzero_log2, add_zero] at h1
          rw [stdPart_add h2Δ_fin hlog4_fin, hst_2Δ, hzero_log4, add_zero] at h2
          exact le_antisymm h2 h1
        have hst_B : stdPart (ε * (x₁.1.1.1 + x₂.1.1.1 - Φ)) =
            heightOfClass K ε f₁.lowerClass + heightOfClass K ε f₂.lowerClass - 2 * hΔ := by
          have hsub_eq :
              ε * (x₁.1.1.1 + x₂.1.1.1 - Φ) = (ε * x₁.1.1.1 + ε * x₂.1.1.1) - ε * Φ := by ring
          have hsum_fin : 0 ≤ ArchimedeanClass.mk (ε * x₁.1.1.1 + ε * x₂.1.1.1) :=
            le_trans (le_min x₁.2 x₂.2) (min_le_mk_add _ _)
          rw [hsub_eq, stdPart_sub hsum_fin hΦ_fin, stdPart_add x₁.2 x₂.2, hst_Φ, hg₁, hg₂]
        have hbr_eq : treeBranchHeight K ε f₁ f₂ =
            min (min (heightOfClass K ε f₁.lowerClass) (heightOfClass K ε f₂.lowerClass)) hΔ := by
          refine le_antisymm ?_ ?_
          · rw [treeBranchHeight_def, ite_eq_right (not_not.mpr hc)]
            refine csSup_le ?_ ?_
            · refine ⟨0, le_rfl, le_min hg₁_nn hg₂_nn, fun l _ hfin hlt ↦ ?_⟩
              rcases eq_bot_or_bot_lt l with rfl | hb
              · rw [f₁.coeff_eq_zero_of_lt ⊥ f₁.bot_lt_lowerClass,
                  f₂.coeff_eq_zero_of_lt ⊥ f₂.bot_lt_lowerClass]
              · exact absurd hlt (not_lt_of_ge (heightOfClass_nonneg K hε_pos hε_inf hb ‹_›))
            · rintro h ⟨_, hh_le, hagree⟩
              refine le_min hh_le ?_
              by_contra hgt
              push Not at hgt
              have hle₁ : f₁.lowerClass ≤ ldiff := by
                by_contra hnot; push Not at hnot
                exact (hgt.trans_le (hh_le.trans (min_le_left _ _))).not_ge
                  (heightOfClass_antitone K hε_pos hε_inf hspec.1 hnot.le
                    f₁.lowerClass_le_one hrep_fin)
              have hle₂ : f₂.lowerClass ≤ ldiff := by
                by_contra hnot; push Not at hnot
                exact (hgt.trans_le (hh_le.trans (min_le_right _ _))).not_ge
                  (heightOfClass_antitone K hε_pos hε_inf hspec.1 hnot.le
                    f₂.lowerClass_le_one hrep_fin)
              have heq_coeff := hagree ldiff hldiff_lt_one.le hrep_fin hgt
              dsimp [f₁, f₂, toAsymptoticFunctionData] at heq_coeff hle₁ hle₂
              rw [circleSpectralCoeff_def, circleSpectralCoeff_def] at heq_coeff
              rw [ite_eq_left hle₁, ite_eq_left hle₂,
                ite_eq_left hldiff_lt_one, ite_eq_left hldiff_lt_one] at heq_coeff
              exact hspec.2.1 heq_coeff
          · rw [treeBranchHeight_def, ite_eq_right (not_not.mpr hc)]
            refine le_csSup
              ⟨min (heightOfClass K ε f₁.lowerClass) (heightOfClass K ε f₂.lowerClass),
                fun _ hh ↦ hh.2.1⟩ ?_
            refine ⟨le_min (le_min hg₁_nn hg₂_nn) hhΔ_nn, min_le_left _ _, fun l _ hfin hlt ↦ ?_⟩
            rcases eq_bot_or_bot_lt l with rfl | hb
            · exact (f₁.coeff_eq_zero_of_lt ⊥ f₁.bot_lt_lowerClass).trans
                (f₂.coeff_eq_zero_of_lt ⊥ f₂.bot_lt_lowerClass).symm
            · have hl₁ := lowerClass_lt_of_heightOfClass_lt K hε_pos hε_inf f₁ hb hfin
                (lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_left _ _)))
              have hl₂ := lowerClass_lt_of_heightOfClass_lt K hε_pos hε_inf f₂ hb hfin
                (lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_right _ _)))
              have hldiff_lt : ldiff < l := by
                by_contra hnot
                push Not at hnot
                have hle_h := heightOfClass_antitone K hε_pos hε_inf hb hnot
                  hldiff_lt_one.le hfin
                exact (lt_of_lt_of_le hlt (min_le_right _ _)).not_ge hle_h
              dsimp [f₁, f₂, toAsymptoticFunctionData] at hl₁ hl₂ ⊢
              rw [circleSpectralCoeff_def, circleSpectralCoeff_def]
              rw [ite_eq_left hl₁.le, ite_eq_left hl₂.le]
              by_cases hl1 : l < archClassOne K
              · rw [ite_eq_left hl1, ite_eq_left hl1]
                exact hspec.2.2 l hldiff_lt
              · rw [ite_eq_right hl1, ite_eq_right hl1]
        rw [hst_B, treePseudoDist_def, hbr_eq]
        set g₁ := heightOfClass K ε f₁.lowerClass
        set g₂ := heightOfClass K ε f₂.lowerClass
        rcases le_total g₁ g₂ with hg12 | hg21
        · rw [min_eq_left hg12, abs_of_nonpos (sub_nonpos.mpr hg12), neg_sub]
          rcases le_total g₁ hΔ with hgh | hhg
          · rw [min_eq_left hgh, max_eq_left (by linarith)]; ring
          · rw [min_eq_right hhg, max_eq_right (by linarith)]; ring
        · rw [min_eq_right hg21, abs_of_nonneg (sub_nonneg.mpr hg21)]
          rcases le_total g₂ hΔ with hgh | hhg
          · rw [min_eq_left hgh, max_eq_left (by linarith)]; ring
          · rw [min_eq_right hhg, max_eq_right (by linarith)]; ring
      · push Not at hΔ_fin
        have hΦ_inf : ArchimedeanClass.mk (ε * Φ) < 0 := by
          have h2_eq : (2 : K) = NonstandardRealExt.toReal (2 : ℝ) :=
            (map_ofNat NonstandardRealExt.toReal 2).symm
          have hlog_pos : 0 < -ε * NonstandardRealExt.starLog |Δ| := by
            have habs_lt1 : |Δ| < 1 := by
              have hlt : archClassOf Δ < archClassOne K := by
                rw [archClassOf_def, archClassOne_def, OrderDual.toDual_lt_toDual]; exact hΔ_inf
              simpa using abs_lt_of_archClassOf_lt hlt
            have hlog_neg : NonstandardRealExt.starLog |Δ| < 0 := by
              by_contra hge; push Not at hge
              have h1 := NonstandardRealExt.starExp_strictMono.monotone hge
              rw [NonstandardRealExt.starExp_zero,
                NonstandardRealExt.starExp_starLog (abs_pos.mpr hΔ_ne)] at h1
              linarith
            nlinarith
          have hlog2_le : -ε * NonstandardRealExt.toReal (Real.log 2) ≤
              -ε * NonstandardRealExt.starLog |Δ| / 2 := by
            have h2_nn : (0 : K) ≤ NonstandardRealExt.toReal (Real.log 2) := by
              rw [← map_zero NonstandardRealExt.toReal]
              exact NonstandardRealExt.toReal.monotone' (Real.log_nonneg (by norm_num))
            nlinarith
          have hΦ_ge : -ε * NonstandardRealExt.starLog |Δ| ≤ ε * Φ := by
            have := mul_le_mul_of_nonneg_left hΦ_lb hε_pos.le; linarith
          by_contra hnot; push Not at hnot
          exact hΔ_fin.not_ge
            (hnot.trans (mk_antitoneOn hlog_pos.le (hlog_pos.le.trans hΦ_ge) hΦ_ge))
        have hB_inf : ArchimedeanClass.mk (ε * (x₁.1.1.1 + x₂.1.1.1 - Φ)) < 0 := by
          by_contra hfin_B; push Not at hfin_B
          have hsum_fin : 0 ≤ ArchimedeanClass.mk (ε * x₁.1.1.1 + ε * x₂.1.1.1) :=
            le_trans (le_min x₁.2 x₂.2) (min_le_mk_add _ _)
          have hΦ_fin : 0 ≤ ArchimedeanClass.mk (ε * Φ) := by
            have hdiff :
                ε * Φ = (ε * x₁.1.1.1 + ε * x₂.1.1.1) - ε * (x₁.1.1.1 + x₂.1.1.1 - Φ) := by ring
            rw [hdiff]; exact le_trans (le_min hsum_fin hfin_B) (min_le_mk_sub _ _)
          exact hΦ_inf.not_ge hΦ_fin
        have hst_B0 : stdPart (ε * (x₁.1.1.1 + x₂.1.1.1 - Φ)) = 0 :=
          stdPart_eq_zero.mpr hB_inf.ne
        have hbr_eq : treeBranchHeight K ε f₁ f₂ =
            min (heightOfClass K ε f₁.lowerClass) (heightOfClass K ε f₂.lowerClass) := by
          refine le_antisymm (treeBranchHeight_le_min K hε_pos hε_inf f₁ f₂) ?_
          rw [treeBranchHeight_def, ite_eq_right (not_not.mpr hc)]
          refine le_csSup ⟨min (heightOfClass K ε f₁.lowerClass) (heightOfClass K ε f₂.lowerClass),
            fun _ hh ↦ hh.2.1⟩ ?_
          refine ⟨le_min hg₁_nn hg₂_nn, le_rfl, fun l _ hfin hlt ↦ ?_⟩
          rcases eq_bot_or_bot_lt l with rfl | hb
          · exact (f₁.coeff_eq_zero_of_lt ⊥ f₁.bot_lt_lowerClass).trans
              (f₂.coeff_eq_zero_of_lt ⊥ f₂.bot_lt_lowerClass).symm
          · have hl₁ := lowerClass_lt_of_heightOfClass_lt K hε_pos hε_inf f₁ hb hfin
              (lt_of_lt_of_le hlt (min_le_left _ _))
            have hl₂ := lowerClass_lt_of_heightOfClass_lt K hε_pos hε_inf f₂ hb hfin
              (lt_of_lt_of_le hlt (min_le_right _ _))
            have hldiff_lt : ldiff < l := by
              by_contra hnot; push Not at hnot
              have hrep0 : archRep K l ≠ 0 := archRep_ne_zero_of_ne_bot hb.ne'
              have hmk_le : ArchimedeanClass.mk Δ ≤ ArchimedeanClass.mk (archRep K l) := by
                change OrderDual.ofDual ldiff ≤ OrderDual.ofDual (archClassOf (archRep K l))
                rw [archClassOf_archRep_of_ne_bot hb.ne']
                exact OrderDual.ofDual_le_ofDual.mpr hnot
              obtain ⟨n, hn⟩ := ArchimedeanClass.mk_le_mk.mp hmk_le
              rw [_root_.nsmul_eq_mul] at hn
              have hn_pos : 0 < n := by
                rcases Nat.eq_zero_or_pos n with rfl | hp
                · simp only [Nat.cast_zero, zero_mul, abs_nonpos_iff] at hn; exact absurd hn hrep0
                · exact hp
              have hnat_eq : (n : K) = NonstandardRealExt.toReal (n : ℝ) := by simp
              rw [hnat_eq] at hn
              have hlog_le : NonstandardRealExt.starLog |archRep K l| ≤
                  NonstandardRealExt.toReal (Real.log n) + NonstandardRealExt.starLog |Δ| := by
                calc
                  NonstandardRealExt.starLog |archRep K l|
                    ≤ NonstandardRealExt.starLog (NonstandardRealExt.toReal (n : ℝ) * |Δ|) :=
                      NonstandardRealExt.starLog_le_starLog (abs_pos.mpr hrep0) hn
                  _ = NonstandardRealExt.toReal (Real.log n) + NonstandardRealExt.starLog |Δ| := by
                      rw [NonstandardRealExt.starLog_mul (by
                        rw [← map_zero NonstandardRealExt.toReal]
                        exact NonstandardRealExt.toReal.monotone'.strictMono_of_injective
                          NonstandardRealExt.toReal.injective (Nat.cast_pos.mpr hn_pos))
                        (abs_pos.mpr hΔ_ne), NonstandardRealExt.starLog_toReal]
              have herr_fin :
                  0 ≤ ArchimedeanClass.mk (ε * NonstandardRealExt.toReal (Real.log n)) := by
                rw [mk_mul]
                exact add_nonneg hε_inf.le (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _)
              have hΔ_fin' : 0 ≤ ArchimedeanClass.mk (-ε * NonstandardRealExt.starLog |Δ|) := by
                have hle_mul : -ε * NonstandardRealExt.starLog |Δ| ≤
                    -ε * NonstandardRealExt.starLog |archRep K l| +
                      ε * NonstandardRealExt.toReal (Real.log n) := by
                  have := mul_le_mul_of_nonpos_left hlog_le (neg_nonpos.mpr hε_pos.le); linarith
                have hsum_fin := le_trans (le_min hfin herr_fin) (min_le_mk_add _ _)
                have hlog_neg : NonstandardRealExt.starLog |Δ| < 0 := by
                  have habs_lt1 : |Δ| < 1 := by
                    have hlt : archClassOf Δ < archClassOne K := by
                      rw [archClassOf_def, archClassOne_def, OrderDual.toDual_lt_toDual]
                      exact hΔ_inf
                    simpa using abs_lt_of_archClassOf_lt hlt
                  by_contra hge; push Not at hge
                  have h1 := NonstandardRealExt.starExp_strictMono.monotone hge
                  rw [NonstandardRealExt.starExp_zero,
                    NonstandardRealExt.starExp_starLog (abs_pos.mpr hΔ_ne)] at h1
                  linarith
                have hpos_lhs : 0 ≤ -ε * NonstandardRealExt.starLog |Δ| := by nlinarith
                exact hsum_fin.trans (mk_antitoneOn hpos_lhs (hpos_lhs.trans hle_mul) hle_mul)
              exact hΔ_fin.not_ge hΔ_fin'
            dsimp [f₁, f₂, toAsymptoticFunctionData] at hl₁ hl₂ ⊢
            rw [circleSpectralCoeff_def, circleSpectralCoeff_def]
            rw [ite_eq_left hl₁.le, ite_eq_left hl₂.le]
            by_cases hl1 : l < archClassOne K
            · rw [ite_eq_left hl1, ite_eq_left hl1]
              exact hspec.2.2 l hldiff_lt
            · rw [ite_eq_right hl1, ite_eq_right hl1]
        rw [hst_B0, max_eq_left (abs_nonneg _), treePseudoDist_def, hbr_eq]
        rcases le_total (heightOfClass K ε f₁.lowerClass)
            (heightOfClass K ε f₂.lowerClass) with hle | hge
        · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
        · rw [min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hge)]; ring

/-- Pseudometric space structure on `HyperbolicFiniteGalaxy K ε` induced by
`hyperbolicAsympDist`. -/
@[instance_reducible]
noncomputable def pseudoMetricSpaceHyperbolicFiniteGalaxy {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) :
    PseudoMetricSpace (HyperbolicFiniteGalaxy K ε) where
  dist x₁ x₂ := hyperbolicAsympDist K ε x₁.1 x₂.1
  dist_self x := hyperbolicAsympDist_self K ε x.1
  dist_comm x₁ x₂ := hyperbolicAsympDist_comm K ε x₁.1 x₂.1
  dist_triangle x₁ x₂ x₃ := by
    rw [theorem_4_1_dist_eq K hε_pos hε_inf x₁ x₃,
      theorem_4_1_dist_eq K hε_pos hε_inf x₁ x₂,
      theorem_4_1_dist_eq K hε_pos hε_inf x₂ x₃]
    exact @dist_triangle (AsymptoticFunctionData K ε)
      (pseudoMetricSpaceAsymptoticFunctionData K hε_pos hε_inf) _ _ _

/-- The asymptotic space $\mathcal{H}_{0,M} = Y / {\approx}$ of the nonstandard hyperbolic plane
${}^*\mathcal{H}_\varepsilon$ (`main.tex:469–470`). -/
abbrev HyperbolicAsympSpace {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε) :
    Type u :=
  @SeparationQuotient (HyperbolicFiniteGalaxy K ε)
    (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf).toUniformSpace.toTopologicalSpace

/-- Canonical `MetricSpace` instance on `HyperbolicAsympSpace K hε_pos hε_inf`. -/
noncomputable instance instMetricSpaceHyperbolicAsympSpace {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) :
    MetricSpace (HyperbolicAsympSpace K hε_pos hε_inf) :=
  @SeparationQuotient.instMetricSpace (HyperbolicFiniteGalaxy K ε)
    (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf)

/-- Quotient projection into `HyperbolicAsympSpace K hε_pos hε_inf`. -/
noncomputable def HyperbolicAsympSpace.mk {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (x : HyperbolicFiniteGalaxy K ε) :
    HyperbolicAsympSpace K hε_pos hε_inf :=
  @SeparationQuotient.mk (HyperbolicFiniteGalaxy K ε)
    (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf).toUniformSpace.toTopologicalSpace x

theorem HyperbolicAsympSpace.dist_mk {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) (x₁ x₂ : HyperbolicFiniteGalaxy K ε) :
    dist (HyperbolicAsympSpace.mk K hε_pos hε_inf x₁)
      (HyperbolicAsympSpace.mk K hε_pos hε_inf x₂) =
      hyperbolicAsympDist K ε x₁.1 x₂.1 :=
  @SeparationQuotient.dist_mk (HyperbolicFiniteGalaxy K ε)
    (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf) x₁ x₂

/-- Canonical map $\mathcal{H}_{0,M} \to \mathcal{F}_M$ sending $[(\rho, \varphi)]$ to
$[(f_\varphi|_{[\lambda(e^{-\rho}), \lambda_0]},\, \lambda(e^{-\rho}))]$ (`main.tex:509–571`). -/
noncomputable def hyperbolicToTreeSpace {ε : K} (hε_pos : 0 < ε)
    (hε_inf : 0 < ArchimedeanClass.mk ε) :
    HyperbolicAsympSpace K hε_pos hε_inf → AsymptoticTreeSpace K hε_pos hε_inf :=
  @SeparationQuotient.lift (HyperbolicFiniteGalaxy K ε)
    (AsymptoticTreeSpace K hε_pos hε_inf)
    (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf).toUniformSpace.toTopologicalSpace
    (fun x ↦ AsymptoticTreeSpace.mk K hε_pos hε_inf
      (toAsymptoticFunctionData K hε_inf x))
    (fun x₁ x₂ h ↦ by
      rw [← dist_eq_zero, AsymptoticTreeSpace.dist_mk,
        ← theorem_4_1_dist_eq K hε_pos hε_inf x₁ x₂]
      change @dist (HyperbolicFiniteGalaxy K ε)
        (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf).toDist x₁ x₂ = 0
      rw [← @SeparationQuotient.dist_mk (HyperbolicFiniteGalaxy K ε)
          (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf),
        (@SeparationQuotient.mk_eq_mk (HyperbolicFiniteGalaxy K ε)
          (pseudoMetricSpaceHyperbolicFiniteGalaxy K
            hε_pos hε_inf).toUniformSpace.toTopologicalSpace
          x₁ x₂).mpr h,
        dist_self])

/-- **Theorem 4.1** (`main.tex:509–571`): for any nonstandard model $M$ and positive infinitesimal
$\varepsilon$, the asymptotic space $\mathcal{H}_{0,M}$ embeds isometrically into the tree space
$\mathcal{F}_M$. -/
theorem theorem_4_1_isometry {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε) :
    Isometry (hyperbolicToTreeSpace K hε_pos hε_inf) := by
  rw [isometry_iff_dist_eq]
  intro x₁ x₂
  obtain ⟨a₁, rfl⟩ := @SeparationQuotient.surjective_mk _
    (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf).toUniformSpace.toTopologicalSpace x₁
  obtain ⟨a₂, rfl⟩ := @SeparationQuotient.surjective_mk _
    (pseudoMetricSpaceHyperbolicFiniteGalaxy K hε_pos hε_inf).toUniformSpace.toTopologicalSpace x₂
  change dist (AsymptoticTreeSpace.mk K hε_pos hε_inf
      (toAsymptoticFunctionData K hε_inf a₁))
    (AsymptoticTreeSpace.mk K hε_pos hε_inf
      (toAsymptoticFunctionData K hε_inf a₂)) =
    dist (HyperbolicAsympSpace.mk K hε_pos hε_inf a₁)
      (HyperbolicAsympSpace.mk K hε_pos hε_inf a₂)
  rw [AsymptoticTreeSpace.dist_mk, HyperbolicAsympSpace.dist_mk,
    theorem_4_1_dist_eq K hε_pos hε_inf a₁ a₂]

end HyperbolicToTreeEmbedding

end Papers.arxiv_2604_13089
