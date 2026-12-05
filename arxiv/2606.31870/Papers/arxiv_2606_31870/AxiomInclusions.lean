module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziano Dalmonte, Jim de Groot,
   "Intuitionistic Monotone Modal Logic: Proof Theory and Semantics", arXiv:2606.31870,
   https://arxiv.org/abs/2606.31870, DOI: https://doi.org/10.4204/EPTCS.447.16. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2606_31870.Syntax

/-!
# Axiom Equivalences, System Inclusions, and the 14 Extensions of $\mathsf{IM}$

This module formalizes the interderivability and rule-equivalence results over $\mathsf{CM}$,
$\mathsf{WM}$, and $\mathsf{IM}$, together with the deductive inclusions and the reduction of any
subset $\mathrm{Ax} \subseteq \{\mathsf{N}, \mathsf{P}, \mathsf{D}, \mathsf{T}, \mathsf{K}\}$ to
one of the fourteen canonical extensions of $\mathsf{IM}$.

## Main declarations

- `Papers.arxiv_2606_31870.CMWithStrProv`, `Papers.arxiv_2606_31870.cmWithStrProv_iff_wmProves`:
  equivalence of $\mathsf{mnc}$ and $\mathsf{str}$ over $\mathsf{CM}$.
- `Papers.arxiv_2606_31870.HilbertProv.str`, `Papers.arxiv_2606_31870.HilbertProv.rd`:
  derivability of $\mathsf{str}$ over $\mathsf{WM}$ and $\mathsf{RD}$ over $\mathsf{WM}\oplus
  \mathsf{D}$.
- `Papers.arxiv_2606_31870.wm_kBox_proves_cBox`, `Papers.arxiv_2606_31870.wm_cBox_proves_kBox`,
  `Papers.arxiv_2606_31870.wm_p_proves_pBox`, `Papers.arxiv_2606_31870.wm_t_proves_d`,
  `Papers.arxiv_2606_31870.wm_n_d_proves_p`, `Papers.arxiv_2606_31870.wm_kDiam_proves_w`,
  `Papers.arxiv_2606_31870.wm_n_proves_iDiam`, `Papers.arxiv_2606_31870.wm_t_proves_p`,
  `Papers.arxiv_2606_31870.wm_k_p_proves_d`, `Papers.arxiv_2606_31870.im_d_proves_p`:
  axiom interderivabilities over $\mathsf{WM}$ and $\mathsf{IM}$.
- `Papers.arxiv_2606_31870.canonical14Systems`, `Papers.arxiv_2606_31870.reduceExtAxioms`,
  `Papers.arxiv_2606_31870.imExtProves_iff_reduceExtAxioms`: canonical 14-system reduction.

## Source correspondence

- `calculus_IM_revision.tex`
  (`\label{lemma:eq axioms}`, lines 375--471):
  `CMWithStrProv`, `cmWithStrProv_iff_wmProves`, `HilbertProv.str`, `HilbertProv.rd`,
  `wm_kBox_proves_cBox`, `wm_cBox_proves_kBox`, `wm_p_proves_pBox`, `wm_t_proves_d`,
  `wm_n_d_proves_p`, `wm_kDiam_proves_w`, `wm_n_proves_iDiam`, `wm_t_proves_p`,
  `wm_k_p_proves_d`, `im_d_proves_p`, `im_kBox_proves_cBox`, `im_cBox_proves_kBox`,
  `im_p_proves_pBox`, `im_t_proves_d`, `im_n_d_proves_p`, `im_kDiam_proves_w`, `im_t_proves_p`,
  `im_k_p_proves_d`, `imExtProves_N_iff_wmExtProves_N`, `imExtProves_mono_D_P`,
  `imExtProves_mono_T_D`, `imExtProves_mono_T_P`, `imExtProves_mono_K_P_D`,
  `imExtProves_K_P_iff_K_D`, `canonical14Systems`, `card_canonical14Systems`,
  `reduceExtAxioms`, `reduceExtAxioms_mem_canonical14Systems`,
  `imExtProves_iff_reduceExtAxioms`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31870

universe u

section AxiomEquivalences

variable {P : Type u}

/-- Constructive monotone modal logic $\mathsf{CM}$ extended with the rule $\mathsf{str}$: from
$(\varphi \land \psi) \to \bot$ derive $(\Box \varphi \land \Diamond \psi) \to \bot$. -/
inductive CMWithStrProv : Formula P → Prop where
  /-- IPL axiom K. -/ | axK_ipl (φ ψ : Formula P) : CMWithStrProv (φ.imp (ψ.imp φ))
  /-- IPL axiom S. -/ | axS_ipl (φ ψ χ : Formula P) :
      CMWithStrProv ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Conjunction introduction. -/ | axAndIntro (φ ψ : Formula P) :
      CMWithStrProv (φ.imp (ψ.imp (φ.and ψ)))
  /-- Left conjunction elimination. -/ | axAndElimL (φ ψ : Formula P) :
      CMWithStrProv ((φ.and ψ).imp φ)
  /-- Right conjunction elimination. -/ | axAndElimR (φ ψ : Formula P) :
      CMWithStrProv ((φ.and ψ).imp ψ)
  /-- Left disjunction introduction. -/ | axOrIntroL (φ ψ : Formula P) :
      CMWithStrProv (φ.imp (φ.or ψ))
  /-- Right disjunction introduction. -/ | axOrIntroR (φ ψ : Formula P) :
      CMWithStrProv (ψ.imp (φ.or ψ))
  /-- Disjunction elimination. -/ | axOrElim (φ ψ χ : Formula P) :
      CMWithStrProv ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Ex falso quodlibet. -/ | axEfq (φ : Formula P) : CMWithStrProv (Formula.bot.imp φ)
  /-- Modus ponens. -/ | mp {φ ψ : Formula P} (h₁ : CMWithStrProv (φ.imp ψ))
      (h₂ : CMWithStrProv φ) : CMWithStrProv ψ
  /-- Uniform substitution. -/ | subst {φ : Formula P} (h : CMWithStrProv φ)
      (σ : P → Formula P) : CMWithStrProv (φ.subst σ)
  /-- Monotonicity rule for $\Box$. -/ | monBox {φ ψ : Formula P}
      (h : CMWithStrProv (φ.imp ψ)) : CMWithStrProv (φ.box.imp ψ.box)
  /-- Monotonicity rule for $\Diamond$. -/ | monDiam {φ ψ : Formula P}
      (h : CMWithStrProv (φ.imp ψ)) : CMWithStrProv (φ.diam.imp ψ.diam)
  /-- Strength rule $\mathsf{str}$. -/ | str {φ ψ : Formula P}
      (h : CMWithStrProv ((φ.and ψ).imp .bot)) : CMWithStrProv ((φ.box.and ψ.diam).imp .bot)

/-- Derivability of the rule $\mathsf{str}$ in any logic extending $\mathsf{WM}$. -/
theorem HilbertProv.str {E : Set (Formula P)} (hWM : wmAxioms ⊆ E) {φ ψ : Formula P}
    (h : HilbertProv E ((φ.and ψ).imp .bot)) :
    HilbertProv E ((φ.box.and ψ.diam).imp .bot) := by
  have h1 : HilbertProv E (ψ.imp φ.neg) := by
    rw [Formula.neg_def]
    exact HilbertProv.imp_swap (HilbertProv.curry h)
  have h2 : HilbertProv E ((φ.box.and ψ.diam).imp (φ.box.and φ.neg.diam)) :=
    HilbertProv.and_imp_and (HilbertProv.imp_refl φ.box) h1.monDiam
  have hmnc : HilbertProv E ((φ.box.and φ.neg.diam).imp .bot) := by
    rw [← axMnc_def]
    exact HilbertProv.ax (hWM (axMnc_mem_wmAxioms φ))
  exact HilbertProv.imp_trans h2 hmnc

private theorem cmWithStrProv_of_cmProves {φ : Formula P} (h : CMProves φ) :
    CMWithStrProv φ := by
  rw [cmProves_def] at h
  induction h with
  | axK_ipl φ ψ => exact .axK_ipl φ ψ
  | axS_ipl φ ψ χ => exact .axS_ipl φ ψ χ
  | axAndIntro φ ψ => exact .axAndIntro φ ψ
  | axAndElimL φ ψ => exact .axAndElimL φ ψ
  | axAndElimR φ ψ => exact .axAndElimR φ ψ
  | axOrIntroL φ ψ => exact .axOrIntroL φ ψ
  | axOrIntroR φ ψ => exact .axOrIntroR φ ψ
  | axOrElim φ ψ χ => exact .axOrElim φ ψ χ
  | axEfq φ => exact .axEfq φ
  | ax hφ => rw [cmAxioms_def] at hφ; exact absurd hφ (Set.notMem_empty _)
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | subst _ σ ih => exact ih.subst σ
  | monBox _ ih => exact ih.monBox
  | monDiam _ ih => exact ih.monDiam

/-- Over $\mathsf{CM}$, adding the rule $\mathsf{str}$ yields the same theorems as $\mathsf{WM}$.
-/
theorem cmWithStrProv_iff_wmProves (φ : Formula P) : CMWithStrProv φ ↔ WMProves φ := by
  rw [wmProves_def]
  constructor
  · intro h
    induction h with
    | axK_ipl φ ψ => exact .axK_ipl φ ψ
    | axS_ipl φ ψ χ => exact .axS_ipl φ ψ χ
    | axAndIntro φ ψ => exact .axAndIntro φ ψ
    | axAndElimL φ ψ => exact .axAndElimL φ ψ
    | axAndElimR φ ψ => exact .axAndElimR φ ψ
    | axOrIntroL φ ψ => exact .axOrIntroL φ ψ
    | axOrIntroR φ ψ => exact .axOrIntroR φ ψ
    | axOrElim φ ψ χ => exact .axOrElim φ ψ χ
    | axEfq φ => exact .axEfq φ
    | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
    | subst _ σ ih => exact ih.subst σ
    | monBox _ ih => exact ih.monBox
    | monDiam _ ih => exact ih.monDiam
    | str _ ih => exact HilbertProv.str Set.Subset.rfl ih
  · intro h
    induction h with
    | axK_ipl φ ψ => exact .axK_ipl φ ψ
    | axS_ipl φ ψ χ => exact .axS_ipl φ ψ χ
    | axAndIntro φ ψ => exact .axAndIntro φ ψ
    | axAndElimL φ ψ => exact .axAndElimL φ ψ
    | axAndElimR φ ψ => exact .axAndElimR φ ψ
    | axOrIntroL φ ψ => exact .axOrIntroL φ ψ
    | axOrIntroR φ ψ => exact .axOrIntroR φ ψ
    | axOrElim φ ψ χ => exact .axOrElim φ ψ χ
    | axEfq φ => exact .axEfq φ
    | ax hψ =>
        rw [wmAxioms_def] at hψ
        rcases hψ with ⟨χ, rfl⟩
        rw [axMnc_def]
        refine CMWithStrProv.str (cmWithStrProv_of_cmProves ?_)
        rw [cmProves_def]
        have hrefl : HilbertProv cmAxioms (χ.neg.imp (χ.imp .bot)) := by
          rw [Formula.neg_def]
          exact HilbertProv.imp_refl (χ.imp .bot)
        exact HilbertProv.uncurry (HilbertProv.imp_swap hrefl)
    | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
    | subst _ σ ih => exact ih.subst σ
    | monBox _ ih => exact ih.monBox
    | monDiam _ ih => exact ih.monDiam

/-- Derivability of the rule $\mathsf{RD}$ in any logic extending $\mathsf{WM} \oplus \mathsf{D}$.
-/
theorem HilbertProv.rd {E : Set (Formula P)}
    (hE : wmAxioms ∪ extAxiomSet {.D} ⊆ E) {φ ψ : Formula P}
    (h : HilbertProv E ((φ.and ψ).imp .bot)) :
    HilbertProv E ((φ.box.and ψ.box).imp .bot) := by
  have hstr : HilbertProv E ((φ.box.and ψ.diam).imp .bot) :=
    HilbertProv.str (Set.subset_union_left.trans hE) h
  have hD : HilbertProv E (ψ.box.imp ψ.diam) := by
    rw [← axD_def]
    exact HilbertProv.ax (hE (Or.inr ((axD_mem_extAxiomSet_iff ψ).mpr rfl)))
  exact HilbertProv.imp_trans (HilbertProv.and_imp_and (HilbertProv.imp_refl φ.box) hD) hstr

/-- $\vdash_{\mathsf{WM} \oplus \mathsf{K}_\Box} \mathsf{C}_\Box$. -/
theorem wm_kBox_proves_cBox (φ ψ : Formula P) :
    HilbertProv (wmAxioms ∪ {χ | ∃ α β, χ = axKBox α β}) (axCBox φ ψ) := by
  rw [axCBox_def]
  have hK : HilbertProv (wmAxioms ∪ {χ | ∃ α β, χ = axKBox α β})
      ((ψ.imp (φ.and ψ)).box.imp (ψ.box.imp (φ.and ψ).box)) := by
    rw [← axKBox_def]
    exact HilbertProv.ax (Or.inr ⟨ψ, φ.and ψ, rfl⟩)
  exact HilbertProv.uncurry
    (HilbertProv.imp_trans (HilbertProv.monBox (HilbertProv.axAndIntro φ ψ)) hK)

/-- $\vdash_{\mathsf{WM} \oplus \mathsf{C}_\Box} \mathsf{K}_\Box$. -/
theorem wm_cBox_proves_kBox (φ ψ : Formula P) :
    HilbertProv (wmAxioms ∪ {χ | ∃ α β, χ = axCBox α β}) (axKBox φ ψ) := by
  rw [axKBox_def]
  have hC : HilbertProv (wmAxioms ∪ {χ | ∃ α β, χ = axCBox α β})
      (((φ.imp ψ).box.and φ.box).imp ((φ.imp ψ).and φ).box) := by
    rw [← axCBox_def]
    exact HilbertProv.ax (Or.inr ⟨φ.imp ψ, φ, rfl⟩)
  exact HilbertProv.curry (HilbertProv.imp_trans hC
    (HilbertProv.monBox (HilbertProv.uncurry (HilbertProv.imp_refl (φ.imp ψ)))))

/-- $\vdash_{\mathsf{WM} \oplus \mathsf{P}} \mathsf{P}_\Box$. -/
theorem wm_p_proves_pBox : WMExtProves {.P} (axPBox : Formula P) := by
  rw [wmExtProves_def, axPBox_def]
  have hstr : HilbertProv (wmExtAxioms {.P})
      (((Formula.bot : Formula P).box.and Formula.top.diam).imp .bot) :=
    HilbertProv.str (wmAxioms_subset_wmExtAxioms (P := P) ({ExtAxiom.P} : Set ExtAxiom))
      (HilbertProv.axAndElimL Formula.bot Formula.top)
  have hP : HilbertProv (wmExtAxioms {.P}) (Formula.top : Formula P).diam := by
    rw [← axP_def]
    exact HilbertProv.ax
      (extAxiomSet_subset_wmExtAxioms _ ((axP_mem_extAxiomSet_iff (P := P)).mpr rfl))
  exact (HilbertProv.imp_swap (HilbertProv.curry hstr)).mp hP

/-- $\vdash_{\mathsf{WM} \oplus \mathsf{T}} \mathsf{D}$. -/
theorem wm_t_proves_d (φ : Formula P) : WMExtProves {.T} (axD φ) := by
  rw [wmExtProves_def, axD_def]
  have hT : HilbertProv (wmExtAxioms {.T}) ((φ.box.imp φ).and (φ.imp φ.diam)) := by
    rw [← axTBox_def, ← axTDiam_def, ← axT_def]
    exact HilbertProv.ax (extAxiomSet_subset_wmExtAxioms _ ((axT_mem_extAxiomSet_iff φ).mpr rfl))
  exact HilbertProv.imp_trans (HilbertProv.and_elimL hT) (HilbertProv.and_elimR hT)

/-- $\vdash_{\mathsf{WM} \oplus \mathsf{N} \oplus \mathsf{D}} \mathsf{P}$. -/
theorem wm_n_d_proves_p : WMExtProves {.N, .D} (axP : Formula P) := by
  rw [wmExtProves_def, axP_def]
  have hD : HilbertProv (wmExtAxioms {.N, .D})
      ((Formula.top : Formula P).box.imp Formula.top.diam) := by
    rw [← axD_def]
    exact HilbertProv.ax (extAxiomSet_subset_wmExtAxioms _
      ((axD_mem_extAxiomSet_iff (Formula.top : Formula P)).mpr (Or.inr rfl)))
  have hN : HilbertProv (wmExtAxioms {.N, .D}) (Formula.top : Formula P).box := by
    rw [← axN_def]
    exact HilbertProv.ax (extAxiomSet_subset_wmExtAxioms _
      ((axN_mem_extAxiomSet_iff (P := P)).mpr (Or.inl rfl)))
  exact hD.mp hN

/-- $\vdash_{\mathsf{WM} \oplus \mathsf{K}_\Diamond} \mathsf{W}$. -/
theorem wm_kDiam_proves_w (φ ψ : Formula P) :
    HilbertProv (wmAxioms ∪ {χ | ∃ α β, χ = axKDiam α β}) (axW φ ψ) := by
  rw [axW_def]
  have hKD : HilbertProv (wmAxioms ∪ {χ | ∃ α β, χ = axKDiam α β})
      ((ψ.imp (φ.and ψ)).box.imp (ψ.diam.imp (φ.and ψ).diam)) := by
    rw [← axKDiam_def]
    exact HilbertProv.ax (Or.inr ⟨ψ, φ.and ψ, rfl⟩)
  exact HilbertProv.uncurry
    (HilbertProv.imp_trans (HilbertProv.monBox (HilbertProv.axAndIntro φ ψ)) hKD)

/-- $\vdash_{\mathsf{WM} \oplus \mathsf{N}} \mathsf{I}_\Diamond$. -/
theorem wm_n_proves_iDiam (φ : Formula P) : WMExtProves {.N} (axIDiam φ) := by
  rw [wmExtProves_def, axIDiam_def]
  have hN : HilbertProv (wmExtAxioms {.N}) (Formula.top : Formula P).box := by
    rw [← axN_def]
    exact HilbertProv.ax
      (extAxiomSet_subset_wmExtAxioms _ ((axN_mem_extAxiomSet_iff (P := P)).mpr rfl))
  exact (HilbertProv.imp_swap (HilbertProv.imp_refl (Formula.top.box.imp φ.diam))).mp hN

/-- $\vdash_{\mathsf{WM} \oplus \mathsf{T}} \mathsf{P}$. -/
theorem wm_t_proves_p : WMExtProves {.T} (axP : Formula P) := by
  rw [wmExtProves_def, axP_def]
  have hT : HilbertProv (wmExtAxioms {.T})
      (((Formula.top : Formula P).box.imp Formula.top).and
        (Formula.top.imp Formula.top.diam)) := by
    rw [← axTBox_def, ← axTDiam_def, ← axT_def]
    exact HilbertProv.ax (extAxiomSet_subset_wmExtAxioms _
      ((axT_mem_extAxiomSet_iff (Formula.top : Formula P)).mpr rfl))
  exact (HilbertProv.and_elimR hT).mp HilbertProv.top_prov

/-- $\vdash_{\mathsf{WM} \oplus \mathsf{K} \oplus \mathsf{P}} \mathsf{D}$. -/
theorem wm_k_p_proves_d (φ : Formula P) : WMExtProves {.K, .P} (axD φ) := by
  rw [wmExtProves_def, axD_def]
  have h1 : HilbertProv (wmExtAxioms {.K, .P}) (φ.box.imp (Formula.top.imp φ).box) :=
    HilbertProv.monBox (HilbertProv.axK_ipl φ Formula.top)
  have hK : HilbertProv (wmExtAxioms {.K, .P}) (axK Formula.top φ) :=
    HilbertProv.ax (extAxiomSet_subset_wmExtAxioms _
      ((axK_mem_extAxiomSet_iff Formula.top φ).mpr (Or.inl rfl)))
  rw [axK_def] at hK
  have hKD : HilbertProv (wmExtAxioms {.K, .P})
      ((Formula.top.imp φ).box.imp (Formula.top.diam.imp φ.diam)) := by
    rw [← axKDiam_def]; exact HilbertProv.and_elimR hK
  have hP : HilbertProv (wmExtAxioms {.K, .P}) (Formula.top : Formula P).diam := by
    rw [← axP_def]
    exact HilbertProv.ax (extAxiomSet_subset_wmExtAxioms _
      ((axP_mem_extAxiomSet_iff (P := P)).mpr (Or.inr rfl)))
  exact (HilbertProv.imp_swap (HilbertProv.imp_trans h1 hKD)).mp hP

/-- $\vdash_{\mathsf{IM} \oplus \mathsf{D}} \mathsf{P}$. -/
theorem im_d_proves_p : IMExtProves {.D} (axP : Formula P) := by
  rw [imExtProves_def, axP_def]
  have hI : HilbertProv (imExtAxioms {.D})
      ((Formula.top.box.imp (Formula.top : Formula P).diam).imp Formula.top.diam) := by
    rw [← axIDiam_def]
    exact HilbertProv.ax (imAxioms_subset_imExtAxioms _ (axIDiam_mem_imAxioms Formula.top))
  have hD : HilbertProv (imExtAxioms {.D})
      ((Formula.top : Formula P).box.imp Formula.top.diam) := by
    rw [← axD_def]
    exact HilbertProv.ax (extAxiomSet_subset_imExtAxioms _
      ((axD_mem_extAxiomSet_iff (Formula.top : Formula P)).mpr rfl))
  exact hI.mp hD

/-- Every theorem of $\mathsf{WM} \oplus \mathrm{Ax}$ is a theorem of
$\mathsf{IM} \oplus \mathrm{Ax}$. -/
theorem WMExtProves.toIMExtProves {Ax : Set ExtAxiom} {φ : Formula P} (h : WMExtProves Ax φ) :
    IMExtProves Ax φ := by
  rw [wmExtProves_def] at h
  rw [imExtProves_def]
  exact h.mono (wmExtAxioms_subset_imExtAxioms Ax)

/-- Every theorem of $\mathsf{WM}$ is a theorem of $\mathsf{IM}$. -/
theorem WMProves.toIMProves {φ : Formula P} (h : WMProves φ) : IMProves φ := by
  rw [wmProves_def] at h
  rw [imProves_def]
  exact h.mono wmAxioms_subset_imAxioms

/-- $\vdash_{\mathsf{IM} \oplus \mathsf{K}_\Box} \mathsf{C}_\Box$. -/
theorem im_kBox_proves_cBox (φ ψ : Formula P) :
    HilbertProv (imAxioms ∪ {χ | ∃ α β, χ = axKBox α β}) (axCBox φ ψ) :=
  (wm_kBox_proves_cBox φ ψ).mono (Set.union_subset_union_left _ wmAxioms_subset_imAxioms)

/-- $\vdash_{\mathsf{IM} \oplus \mathsf{C}_\Box} \mathsf{K}_\Box$. -/
theorem im_cBox_proves_kBox (φ ψ : Formula P) :
    HilbertProv (imAxioms ∪ {χ | ∃ α β, χ = axCBox α β}) (axKBox φ ψ) :=
  (wm_cBox_proves_kBox φ ψ).mono (Set.union_subset_union_left _ wmAxioms_subset_imAxioms)

/-- $\vdash_{\mathsf{IM} \oplus \mathsf{P}} \mathsf{P}_\Box$. -/
theorem im_p_proves_pBox : IMExtProves {.P} (axPBox : Formula P) :=
  wm_p_proves_pBox.toIMExtProves

/-- $\vdash_{\mathsf{IM} \oplus \mathsf{T}} \mathsf{D}$. -/
theorem im_t_proves_d (φ : Formula P) : IMExtProves {.T} (axD φ) :=
  (wm_t_proves_d φ).toIMExtProves

/-- $\vdash_{\mathsf{IM} \oplus \mathsf{N} \oplus \mathsf{D}} \mathsf{P}$. -/
theorem im_n_d_proves_p : IMExtProves {.N, .D} (axP : Formula P) :=
  wm_n_d_proves_p.toIMExtProves

/-- $\vdash_{\mathsf{IM} \oplus \mathsf{K}_\Diamond} \mathsf{W}$. -/
theorem im_kDiam_proves_w (φ ψ : Formula P) :
    HilbertProv (imAxioms ∪ {χ | ∃ α β, χ = axKDiam α β}) (axW φ ψ) :=
  (wm_kDiam_proves_w φ ψ).mono (Set.union_subset_union_left _ wmAxioms_subset_imAxioms)

/-- $\vdash_{\mathsf{IM} \oplus \mathsf{T}} \mathsf{P}$. -/
theorem im_t_proves_p : IMExtProves {.T} (axP : Formula P) :=
  wm_t_proves_p.toIMExtProves

/-- $\vdash_{\mathsf{IM} \oplus \mathsf{K} \oplus \mathsf{P}} \mathsf{D}$. -/
theorem im_k_p_proves_d (φ : Formula P) : IMExtProves {.K, .P} (axD φ) :=
  (wm_k_p_proves_d φ).toIMExtProves

/-- Monotonicity of `IMExtProves` with respect to inclusion of extension axiom sets. -/
theorem imExtProves_mono {Ax₁ Ax₂ : Set ExtAxiom} (h : Ax₁ ⊆ Ax₂) {φ : Formula P}
    (hprov : IMExtProves Ax₁ φ) : IMExtProves Ax₂ φ := by
  rw [imExtProves_def] at hprov ⊢
  exact hprov.mono (imExtAxioms_mono h)

/-- Over any extension containing $\mathsf{N}$, $\mathsf{IM} \oplus \mathrm{Ax}$ and
$\mathsf{WM} \oplus \mathrm{Ax}$ have the same theorems. -/
theorem imExtProves_N_iff_wmExtProves_N {Ax : Set ExtAxiom} (hN : .N ∈ Ax) (φ : Formula P) :
    IMExtProves Ax φ ↔ WMExtProves Ax φ := by
  refine ⟨fun h ↦ ?_, WMExtProves.toIMExtProves⟩
  rw [imExtProves_def] at h
  rw [wmExtProves_def]
  refine HilbertProv.of_subset_prov (fun χ hχ ↦ ?_) h
  rw [imExtAxioms_def, imAxioms_def] at hχ
  rcases hχ with (hWM | ⟨ψ, rfl⟩) | hAx
  · exact HilbertProv.ax (wmAxioms_subset_wmExtAxioms Ax hWM)
  · have hsub : wmExtAxioms {.N} ⊆ (wmExtAxioms Ax : Set (Formula P)) := by
      rw [wmExtAxioms_def, wmExtAxioms_def]
      exact Set.union_subset_union_right _ (extAxiomSet_mono (Set.singleton_subset_iff.mpr hN))
    exact ((wmExtProves_def {.N} _).mp (wm_n_proves_iDiam ψ)).mono hsub
  · exact HilbertProv.ax (extAxiomSet_subset_wmExtAxioms Ax hAx)

private theorem imExtProves_insert_iff_of {a : ExtAxiom} {Ax : Set ExtAxiom}
    (hinst : ∀ χ : Formula P, χ ∈ extAxiomInstances a → IMExtProves Ax χ) (φ : Formula P) :
    IMExtProves (insert a Ax) φ ↔ IMExtProves Ax φ := by
  refine ⟨fun h ↦ ?_, imExtProves_mono (Set.subset_insert a Ax)⟩
  rw [imExtProves_def] at h ⊢
  refine HilbertProv.of_subset_prov (fun χ hχ ↦ ?_) h
  rw [imExtAxioms_def] at hχ
  rcases hχ with hIM | hAx
  · exact HilbertProv.ax (imAxioms_subset_imExtAxioms Ax hIM)
  · rcases mem_extAxiomSet_iff.mp hAx with ⟨b, rfl | hb, hmem⟩
    · exact (imExtProves_def Ax χ).mp (hinst χ hmem)
    · exact HilbertProv.ax (extAxiomSet_subset_imExtAxioms Ax
        (mem_extAxiomSet_iff.mpr ⟨b, hb, hmem⟩))

/-- Adding $\mathsf{P}$ to an extension of $\mathsf{IM}$ that already contains $\mathsf{D}$ does
not change the theorems. -/
theorem imExtProves_insert_P_iff_of_D {Ax : Set ExtAxiom} (hD : .D ∈ Ax) (φ : Formula P) :
    IMExtProves (insert .P Ax) φ ↔ IMExtProves Ax φ :=
  imExtProves_insert_iff_of (fun _ hmem ↦ by
    rw [extAxiomInstances_P, Set.mem_singleton_iff] at hmem; subst hmem
    exact imExtProves_mono (Set.singleton_subset_iff.mpr hD) im_d_proves_p) φ

/-- Inclusion $\mathsf{IM} \oplus \mathsf{P} \oplus \mathrm{Ax} \subseteq
\mathsf{IM} \oplus \mathsf{D} \oplus \mathrm{Ax}$. -/
theorem imExtProves_mono_D_P {Ax : Set ExtAxiom} {φ : Formula P}
    (h : IMExtProves (insert .P Ax) φ) : IMExtProves (insert .D Ax) φ :=
  (imExtProves_insert_P_iff_of_D (Set.mem_insert ExtAxiom.D Ax) φ).mp
    (imExtProves_mono (Set.insert_subset_insert (Set.subset_insert ExtAxiom.D Ax)) h)

/-- Adding $\mathsf{D}$ to an extension of $\mathsf{IM}$ that already contains $\mathsf{T}$ does
not change the theorems. -/
theorem imExtProves_insert_D_iff_of_T {Ax : Set ExtAxiom} (hT : .T ∈ Ax) (φ : Formula P) :
    IMExtProves (insert .D Ax) φ ↔ IMExtProves Ax φ :=
  imExtProves_insert_iff_of (fun _ hmem ↦ by
    rw [extAxiomInstances_D] at hmem; rcases hmem with ⟨ψ, rfl⟩
    exact imExtProves_mono (Set.singleton_subset_iff.mpr hT) (im_t_proves_d ψ)) φ

/-- Inclusion $\mathsf{IM} \oplus \mathsf{D} \oplus \mathrm{Ax} \subseteq
\mathsf{IM} \oplus \mathsf{T} \oplus \mathrm{Ax}$. -/
theorem imExtProves_mono_T_D {Ax : Set ExtAxiom} {φ : Formula P}
    (h : IMExtProves (insert .D Ax) φ) : IMExtProves (insert .T Ax) φ :=
  (imExtProves_insert_D_iff_of_T (Set.mem_insert ExtAxiom.T Ax) φ).mp
    (imExtProves_mono (Set.insert_subset_insert (Set.subset_insert ExtAxiom.T Ax)) h)

/-- Adding $\mathsf{P}$ to an extension of $\mathsf{IM}$ that already contains $\mathsf{T}$ does
not change the theorems. -/
theorem imExtProves_insert_P_iff_of_T {Ax : Set ExtAxiom} (hT : .T ∈ Ax) (φ : Formula P) :
    IMExtProves (insert .P Ax) φ ↔ IMExtProves Ax φ :=
  imExtProves_insert_iff_of (fun _ hmem ↦ by
    rw [extAxiomInstances_P, Set.mem_singleton_iff] at hmem; subst hmem
    exact imExtProves_mono (Set.singleton_subset_iff.mpr hT) im_t_proves_p) φ

/-- Inclusion $\mathsf{IM} \oplus \mathsf{P} \oplus \mathrm{Ax} \subseteq
\mathsf{IM} \oplus \mathsf{T} \oplus \mathrm{Ax}$. -/
theorem imExtProves_mono_T_P {Ax : Set ExtAxiom} {φ : Formula P}
    (h : IMExtProves (insert .P Ax) φ) : IMExtProves (insert .T Ax) φ :=
  (imExtProves_insert_P_iff_of_T (Set.mem_insert ExtAxiom.T Ax) φ).mp
    (imExtProves_mono (Set.insert_subset_insert (Set.subset_insert ExtAxiom.T Ax)) h)

/-- Adding $\mathsf{D}$ to an extension of $\mathsf{IM}$ that already contains $\mathsf{K}$ and
$\mathsf{P}$ does not change the theorems. -/
theorem imExtProves_insert_D_iff_of_K_P {Ax : Set ExtAxiom} (hK : .K ∈ Ax) (hP : .P ∈ Ax)
    (φ : Formula P) : IMExtProves (insert .D Ax) φ ↔ IMExtProves Ax φ :=
  imExtProves_insert_iff_of (fun _ hmem ↦ by
    rw [extAxiomInstances_D] at hmem; rcases hmem with ⟨ψ, rfl⟩
    have hKP : ({.K, .P} : Set ExtAxiom) ⊆ Ax := by
      intro x hx; rcases hx with rfl | rfl <;> assumption
    exact imExtProves_mono hKP (im_k_p_proves_d ψ)) φ

/-- Inclusion $\mathsf{IM} \oplus \mathsf{K} \oplus \mathsf{D} \oplus \mathrm{Ax} \subseteq
\mathsf{IM} \oplus \mathsf{K} \oplus \mathsf{P} \oplus \mathrm{Ax}$. -/
theorem imExtProves_mono_K_P_D {Ax : Set ExtAxiom} {φ : Formula P}
    (h : IMExtProves (insert .D (insert .K Ax)) φ) :
    IMExtProves (insert .P (insert .K Ax)) φ := by
  have hK : ExtAxiom.K ∈ insert ExtAxiom.P (insert ExtAxiom.K Ax) :=
    Set.mem_insert_of_mem ExtAxiom.P (Set.mem_insert ExtAxiom.K Ax)
  have hP : ExtAxiom.P ∈ insert ExtAxiom.P (insert ExtAxiom.K Ax) :=
    Set.mem_insert ExtAxiom.P _
  exact (imExtProves_insert_D_iff_of_K_P hK hP φ).mp
    (imExtProves_mono
      (Set.insert_subset_insert (Set.subset_insert ExtAxiom.P (insert ExtAxiom.K Ax))) h)

/-- Equivalence $\mathsf{IM} \oplus \mathsf{K} \oplus \mathsf{P} \oplus \mathrm{Ax} =
\mathsf{IM} \oplus \mathsf{K} \oplus \mathsf{D} \oplus \mathrm{Ax}$. -/
theorem imExtProves_K_P_iff_K_D {Ax : Set ExtAxiom} (φ : Formula P) :
    IMExtProves (insert .P (insert .K Ax)) φ ↔ IMExtProves (insert .D (insert .K Ax)) φ :=
  ⟨imExtProves_mono_D_P, imExtProves_mono_K_P_D⟩

end AxiomEquivalences

/-! ### Canonical 14-System Classification -/

section FourteenSystems

variable {P : Type u}

/-- The fourteen canonical extension axiom sets of $\mathsf{IM}$ depicted in the inclusion
diagram of Section 2.1. -/
def canonical14Systems : Finset (Finset ExtAxiom) :=
  {∅, {.N}, {.K}, {.N, .K},
   {.P}, {.N, .P},
   {.D}, {.N, .D}, {.K, .D}, {.N, .K, .D},
   {.T}, {.N, .T}, {.K, .T}, {.N, .K, .T}}

/-- Definitional expansion of `canonical14Systems`. -/
theorem canonical14Systems_def :
    canonical14Systems =
      ({∅, {.N}, {.K}, {.N, .K},
        {.P}, {.N, .P},
        {.D}, {.N, .D}, {.K, .D}, {.N, .K, .D},
        {.T}, {.N, .T}, {.K, .T}, {.N, .K, .T}} : Finset (Finset ExtAxiom)) := by rfl

/-- There are 14 canonical extension axiom sets in `canonical14Systems`. -/
theorem card_canonical14Systems : canonical14Systems.card = 14 := by
  rw [canonical14Systems_def]; decide

/-- Maps an arbitrary set `Ax : Set ExtAxiom` to its canonical representative among the 14
extension systems of $\mathsf{IM}$. -/
noncomputable def reduceExtAxioms (Ax : Set ExtAxiom) : Finset ExtAxiom := by
  classical
  let nk : Finset ExtAxiom :=
    (if .N ∈ Ax then {.N} else ∅) ∪ (if .K ∈ Ax then {.K} else ∅)
  exact
    if .T ∈ Ax then nk ∪ {.T}
    else if .D ∈ Ax then nk ∪ {.D}
    else if .P ∈ Ax then
      if .K ∈ Ax then nk ∪ {.D} else nk ∪ {.P}
    else nk

/-- For every `Ax : Set ExtAxiom`, `reduceExtAxioms Ax` belongs to `canonical14Systems`. -/
theorem reduceExtAxioms_mem_canonical14Systems (Ax : Set ExtAxiom) :
    reduceExtAxioms Ax ∈ canonical14Systems := by
  classical
  simp only [reduceExtAxioms, canonical14Systems_def]
  by_cases hN : ExtAxiom.N ∈ Ax <;> by_cases hK : ExtAxiom.K ∈ Ax <;>
    by_cases hT : ExtAxiom.T ∈ Ax <;> by_cases hD : ExtAxiom.D ∈ Ax <;>
    by_cases hP : ExtAxiom.P ∈ Ax <;> simp [hN, hK, hT, hD, hP]

/-- Every extension $\mathsf{IM} \oplus \mathrm{Ax}$ is deductively equivalent to its canonical
representative in `canonical14Systems`. -/
theorem imExtProves_iff_reduceExtAxioms (Ax : Set ExtAxiom) (φ : Formula P) :
    IMExtProves Ax φ ↔ IMExtProves (reduceExtAxioms Ax : Set ExtAxiom) φ := by
  classical
  have hprov_equiv : ∀ {A₁ A₂ : Set ExtAxiom},
      (∀ a ∈ A₁, ∀ χ : Formula P, χ ∈ extAxiomInstances a → IMExtProves A₂ χ) →
      (∀ a ∈ A₂, ∀ χ : Formula P, χ ∈ extAxiomInstances a → IMExtProves A₁ χ) →
      (IMExtProves A₁ φ ↔ IMExtProves A₂ φ) := by
    intro A₁ A₂ h₁₂ h₂₁
    constructor <;> intro h
    · rw [imExtProves_def] at h ⊢
      refine HilbertProv.of_subset_prov (fun χ hχ ↦ ?_) h
      rw [imExtAxioms_def] at hχ
      rcases hχ with hIM | hAx
      · exact HilbertProv.ax (imAxioms_subset_imExtAxioms A₂ hIM)
      · rcases mem_extAxiomSet_iff.mp hAx with ⟨a, ha, hm⟩
        exact (imExtProves_def A₂ χ).mp (h₁₂ a ha χ hm)
    · rw [imExtProves_def] at h ⊢
      refine HilbertProv.of_subset_prov (fun χ hχ ↦ ?_) h
      rw [imExtAxioms_def] at hχ
      rcases hχ with hIM | hAx
      · exact HilbertProv.ax (imAxioms_subset_imExtAxioms A₁ hIM)
      · rcases mem_extAxiomSet_iff.mp hAx with ⟨a, ha, hm⟩
        exact (imExtProves_def A₁ χ).mp (h₂₁ a ha χ hm)
  have hmem_self : ∀ {A : Set ExtAxiom} {a : ExtAxiom} (ha : a ∈ A) (χ : Formula P),
      χ ∈ extAxiomInstances a → IMExtProves A χ := fun ha χ hm ↦
    (imExtProves_def _ χ).mpr (HilbertProv.ax (extAxiomSet_subset_imExtAxioms _
      (mem_extAxiomSet_iff.mpr ⟨_, ha, hm⟩)))
  refine hprov_equiv (fun a ha χ hm ↦ ?_) (fun a ha χ hm ↦ ?_)
  · cases a with
    | N =>
        have hN_red : ExtAxiom.N ∈ (reduceExtAxioms Ax : Set ExtAxiom) := by
          simp only [reduceExtAxioms, Finset.mem_coe]
          by_cases hK : ExtAxiom.K ∈ Ax <;> by_cases hT : ExtAxiom.T ∈ Ax <;>
            by_cases hD : ExtAxiom.D ∈ Ax <;> by_cases hP : ExtAxiom.P ∈ Ax <;>
            simp [ha, hK, hT, hD, hP]
        exact hmem_self hN_red χ hm
    | K =>
        have hK_red : ExtAxiom.K ∈ (reduceExtAxioms Ax : Set ExtAxiom) := by
          simp only [reduceExtAxioms, Finset.mem_coe]
          by_cases hN : ExtAxiom.N ∈ Ax <;> by_cases hT : ExtAxiom.T ∈ Ax <;>
            by_cases hD : ExtAxiom.D ∈ Ax <;> by_cases hP : ExtAxiom.P ∈ Ax <;>
            simp [hN, ha, hT, hD, hP]
        exact hmem_self hK_red χ hm
    | T =>
        have hT_red : ExtAxiom.T ∈ (reduceExtAxioms Ax : Set ExtAxiom) := by
          simp [reduceExtAxioms, ha]
        exact hmem_self hT_red χ hm
    | D =>
        rw [extAxiomInstances_D] at hm; rcases hm with ⟨ψ, rfl⟩
        by_cases hT : ExtAxiom.T ∈ Ax
        · have hT_red : ExtAxiom.T ∈ (reduceExtAxioms Ax : Set ExtAxiom) := by
            simp [reduceExtAxioms, hT]
          exact imExtProves_mono (Set.singleton_subset_iff.mpr hT_red) (im_t_proves_d ψ)
        · have hD_red : ExtAxiom.D ∈ (reduceExtAxioms Ax : Set ExtAxiom) := by
            simp [reduceExtAxioms, hT, ha]
          exact hmem_self hD_red (axD ψ) (by simp)
    | P =>
        rw [extAxiomInstances_P, Set.mem_singleton_iff] at hm; subst hm
        by_cases hT : ExtAxiom.T ∈ Ax
        · have hT_red : ExtAxiom.T ∈ (reduceExtAxioms Ax : Set ExtAxiom) := by
            simp [reduceExtAxioms, hT]
          exact imExtProves_mono (Set.singleton_subset_iff.mpr hT_red) im_t_proves_p
        · by_cases hD : ExtAxiom.D ∈ Ax
          · have hD_red : ExtAxiom.D ∈ (reduceExtAxioms Ax : Set ExtAxiom) := by
              simp [reduceExtAxioms, hT, hD]
            exact imExtProves_mono (Set.singleton_subset_iff.mpr hD_red) im_d_proves_p
          · by_cases hK : ExtAxiom.K ∈ Ax
            · have hD_red : ExtAxiom.D ∈ (reduceExtAxioms Ax : Set ExtAxiom) := by
                simp [reduceExtAxioms, hT, hD, ha, hK]
              exact imExtProves_mono (Set.singleton_subset_iff.mpr hD_red) im_d_proves_p
            · have hP_red : ExtAxiom.P ∈ (reduceExtAxioms Ax : Set ExtAxiom) := by
                simp [reduceExtAxioms, hT, hD, ha, hK]
              exact hmem_self hP_red axP (by simp)
  · simp only [Finset.mem_coe, reduceExtAxioms] at ha
    have hite_branch : ∀ {x : ExtAxiom}
        (h : a ∈ (if x ∈ Ax then ({x} : Finset ExtAxiom) else ∅)), IMExtProves Ax χ := by
      intro x h
      by_cases hx : x ∈ Ax
      · simp only [hx, ↓reduceIte, Finset.mem_singleton] at h; subst h; exact hmem_self hx χ hm
      · simp only [hx, ↓reduceIte] at h; exact absurd h (Finset.notMem_empty _)
    by_cases hT : ExtAxiom.T ∈ Ax
    · simp only [hT, ↓reduceIte, Finset.mem_union, Finset.mem_singleton] at ha
      rcases ha with (hN | hK) | rfl
      · exact hite_branch hN
      · exact hite_branch hK
      · exact hmem_self hT χ hm
    · by_cases hD : ExtAxiom.D ∈ Ax
      · simp only [hT, hD, ↓reduceIte, Finset.mem_union, Finset.mem_singleton] at ha
        rcases ha with (hN | hK) | rfl
        · exact hite_branch hN
        · exact hite_branch hK
        · exact hmem_self hD χ hm
      · by_cases hP : ExtAxiom.P ∈ Ax
        · by_cases hK : ExtAxiom.K ∈ Ax
          · simp only [hT, hD, hP, hK, ↓reduceIte, Finset.mem_union, Finset.mem_singleton] at ha
            rcases ha with (hN | rfl) | rfl
            · exact hite_branch hN
            · exact hmem_self hK χ hm
            · rw [extAxiomInstances_D] at hm; rcases hm with ⟨ψ, rfl⟩
              have hKP : ({.K, .P} : Set ExtAxiom) ⊆ Ax := by
                intro x hx; rcases hx with rfl | rfl <;> assumption
              exact imExtProves_mono hKP (im_k_p_proves_d ψ)
          · simp only [hT, hD, hP, hK, ↓reduceIte, Finset.mem_union, Finset.mem_singleton] at ha
            rcases ha with (hN | hKf) | rfl
            · exact hite_branch hN
            · exact absurd hKf (Finset.notMem_empty _)
            · exact hmem_self hP χ hm
        · simp only [hT, hD, hP, ↓reduceIte, Finset.mem_union] at ha
          rcases ha with hN | hK
          · exact hite_branch hN
          · exact hite_branch hK

end FourteenSystems

end Papers.arxiv_2606_31870

end
