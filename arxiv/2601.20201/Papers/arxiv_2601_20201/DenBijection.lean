module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Yongzhou Wen, Sherry H. F.
   Yan, "Further refinements of Euler-Mahonian statistics for multipermutations",
   arXiv:2601.20201 (v1), https://arxiv.org/abs/2601.20201. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20201.DenForwardStats
public import Papers.arxiv_2601_20201.DenInverse
public import Papers.arxiv_2601_20201.DenSteps

/-!
# The $\Phi^{\mathrm{den}}_{g, h}$ Bijection, Inverse Recovery, and Generating Sums

Establishes full pair recovery for $\psi_{n, g, h} \circ \phi_{n, g, h}$, step weight and
excedance transitions, diagonal partition bounds, injectivity, bundled equivalences, and
univariate and fiberwise generating-sum identities for $\Phi^{\mathrm{den}}_{g, h}$ in Lean with
standard Lean axioms:

1. **Full pair recovery and step invariants**:
   `denPsi_denPhi` proving $\psi_{n, g, h}(\phi_{n, g, h}(w, c)) = (w, c)$, together with
   `gDen_phiDenWord_succ`, `denPsi_phiDenWord_succ`, and `gDen_phiDen_snoc` establishing
   $g\mathrm{den}_h(\Phi^{\mathrm{den}}_{g, h}(w, \lambda)) = g\mathrm{den}_h(w) + |\lambda|$.
2. **Excedance transition and diagonal partition bounds**:
   `gExc_phiDenWord_succ`, `gExc_phiDenWord_mono`, `gExc_le_gExc_phiDen_snoc`, and
   `partDiagCond_phiDen_snoc` proving $\lambda_{t - s} \ge t + \delta_\ell + \gamma_g \ge
   \lambda_{t - s + 1}$ where $s = g\mathrm{exc}_\ell(w)$ and
   $t = g\mathrm{exc}_\ell(\Phi^{\mathrm{den}}_{g, h}(w, \lambda))$.
3. **Injectivity, bundled bijection, and generating-sum recurrences**:
   `phiDen_injective_aux`, `phiDenSnocEquiv`, and `phiDenEquiv` establishing
   $\mathfrak{S}_{M'} \times \mathcal{P}(k_n, m') \simeq \mathfrak{S}_M$ together with weight
   additivity `gDen_phiDenEquiv`, excedance monotonicity `gExc_le_gExc_phiDenEquiv`, diagonal
   bounds `partDiagCond_phiDenEquiv`, `gExc_phiDenEquiv_eq_iff`, the univariate factorization
   `sum_pow_gDen_eq_mul_qBinom`, and the fiberwise identity `sum_pow_gDen_filter_gExc_eq`.

## Main declarations

- `Papers.arxiv_2601_20201.denPsi_denPhi`: full pair recovery under
  $\psi_{n, g, h} \circ \phi_{n, g, h}$.
- `Papers.arxiv_2601_20201.gDen_phiDenWord_succ`,
  `Papers.arxiv_2601_20201.denPsi_phiDenWord_succ`,
  `Papers.arxiv_2601_20201.gDen_phiDen_snoc`: step weight, step inverse, and cumulative
  Denert additivity.
- `Papers.arxiv_2601_20201.gExc_phiDenWord_succ`,
  `Papers.arxiv_2601_20201.gExc_phiDenWord_mono`,
  `Papers.arxiv_2601_20201.gExc_le_gExc_phiDen_snoc`,
  `Papers.arxiv_2601_20201.partDiagCond_phiDen_snoc`: refined excedance transition and diagonal
  threshold bounds on `Fin.snoc k' a`.
- `Papers.arxiv_2601_20201.phiDenSnocEquiv`, `Papers.arxiv_2601_20201.phiDenEquiv`,
  `Papers.arxiv_2601_20201.gDen_phiDenEquiv`,
  `Papers.arxiv_2601_20201.gExc_le_gExc_phiDenEquiv`,
  `Papers.arxiv_2601_20201.partDiagCond_phiDenEquiv`,
  `Papers.arxiv_2601_20201.gExc_phiDenEquiv_eq_iff`: bundled bijections and invariants.
- `Papers.arxiv_2601_20201.sum_pow_gDen_eq_mul_qBinom`,
  `Papers.arxiv_2601_20201.sum_pow_gDen_snoc_eq`,
  `Papers.arxiv_2601_20201.sum_pow_gDen_filter_gExc_eq`: univariate and fiberwise generating-sum
  recurrences for $g\mathrm{den}_h$ and $g\mathrm{exc}_\ell$.

## Source correspondence

Source: `den1.31.tex` (`arXiv:2601.20201v1`), Section 2 Theorem 2.1
(lines 581–591), generating-sum steps (lines 622–627 and 648–654), Subsection 2.1 Lemma 2.7
(lines 1570–1609), and Subsection 2.2 (lines 1846–1916):
- Lines 1570–1609 (Lemma 2.7): `denPsi_denPhi`.
- Lines 1846–1871 (Lemma 2.9): `gDen_phiDenWord_succ`,
  `denPsi_phiDenWord_succ`, `gDen_phiDen_snoc`.
- Lines 1874–1910 (Lemma 2.10): `gExc_phiDenWord_succ`,
  `gExc_phiDenWord_mono`, `gExc_le_gExc_phiDen_snoc`, `partDiagCond_phiDen_snoc`.
- Lines 581–591 & 1913–1916 (Theorem 2.1): `phiDenSnocEquiv`, `phiDenSnocEquiv_apply_coe`,
  `phiDenEquiv`,
  `phiDenEquiv_apply_coe`, `gDen_phiDenEquiv`, `gExc_le_gExc_phiDenEquiv`,
  `partDiagCond_phiDenEquiv`, `thresh_le_part_phiDenEquiv`, `part_le_thresh_phiDenEquiv`,
  `gExc_phiDenEquiv_eq_iff`.
- Lines 622–627 & 648–654: `sum_pow_gDen_eq_mul_qBinom`, `sum_pow_gDen_snoc_eq`,
  `sum_pow_gDen_filter_gExc_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20201

/-! ### 1. Full Pair Recovery (Lemma 2.7) and Step Weight Invariants (Lemma 2.9) -/

section RecoveryAndStepWeight

/-- Full pair recovery under $\psi_{n, g, h} \circ \phi_{n, g, h}$: for $1 \le g$,
$\max(g + 1, h) \le n_0 + 1$, $w \in \mathfrak{S}_{M' \cup \{n^b\}}$, and $c \le m'$, if $w$ has
no occurrence of $n_0 + 1$ strictly left of space $y = \mathrm{gDenSpaceOfLabel}\ k'\ g\ h\ w\ c$,
then `denPsi k' g h (denPhi k' g h w c) = (w, c)`. -/
theorem denPsi_denPhi {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c : ℕ} (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n₀ + 1) {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b))
    (hc : c ≤ multSum k')
    (hno_n : ∀ j : ℕ, (hj : j + 1 < gDenSpaceOfLabel k' g h w c) →
      w[j]'(by
        have := gDenSpaceOfLabel_bounds k' g h w c; have := length_of_mem_multiPerms hw
        simp [multSum_snoc] at *; omega) ≠ n₀ + 1) :
    denPsi k' g h (denPhi k' g h w c) = (w, c) := by
  have hw_rec := denPsiWord_denPhi hg hn hw hc hno_n
  have hgden := gDen_denPhi hg hn hw hc hno_n
  have hleft := denPsiLeftmostN_denPhi hg hw hc hno_n
  rw [denPsi_def]
  dsimp only
  rw [hw_rec, hleft]
  by_cases hc0 : c = 0
  · subst hc0
    rw [gDenSpaceOfLabel_zero hg hw, ite_eq_left rfl]
  · have hlbl := gDenLabel_gDenSpaceOfLabel (h := h) hg hw hc
    have hne : gDenSpaceOfLabel k' g h w c ≠ multSum k' + 1 := fun heq ↦ by
      rw [heq, gDenLabel_last] at hlbl
      exact hc0 hlbl.symm
    rw [ite_eq_right hne, hgden, Nat.add_sub_cancel_left]

/-- Single-step Denert increment along $\Phi^{\mathrm{den}}_{g, h}$: for $0 \le b < a$,
$g\mathrm{den}_h(w^{(b + 1)}) = g\mathrm{den}_h(w^{(b)}) + a^{(b)}_{y_b}$. -/
theorem gDen_phiDenWord_succ {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n₀ + 1) {w : List ℕ} (hw : w ∈ multiPerms k')
    {lam : Fin a → ℕ} (hlam : lam ∈ boundedPartitions a (multSum k'))
    {b : ℕ} (hb : b < a) :
    gDen g h (phiDenWord k' g h (b + 1) w lam) =
      gDen g h (phiDenWord k' g h b w lam) + phiDenChosenLabel k' g h b w lam := by
  have hwb := phiDenWord_mem_multiPerms (h := h) hg hw hlam hb.le
  have hc_le := phiDenChosenLabel_le_multSum (h := h) hg hw hlam hb
  have hsp := gDenSpaceOfLabel_phiDenChosenLabel (h := h) hg hw hlam hb
  rw [phiDenWord_succ]
  refine gDen_denPhi hg hn hwb hc_le fun j hj ↦ ?_
  rw [hsp] at hj
  exact getElem_phiDenWord_ne_top_of_lt_phiDenY hg hn hw hlam hb hj

/-- Single-step inverse recovery along $\Phi^{\mathrm{den}}_{g, h}$: for $0 \le b < a$,
$\psi_{n, g, h}(w^{(b + 1)}) = (w^{(b)}, a^{(b)}_{y_b})$. -/
theorem denPsi_phiDenWord_succ {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n₀ + 1) {w : List ℕ} (hw : w ∈ multiPerms k')
    {lam : Fin a → ℕ} (hlam : lam ∈ boundedPartitions a (multSum k'))
    {b : ℕ} (hb : b < a) :
    denPsi k' g h (phiDenWord k' g h (b + 1) w lam) =
      (phiDenWord k' g h b w lam, phiDenChosenLabel k' g h b w lam) := by
  have hwb := phiDenWord_mem_multiPerms (h := h) hg hw hlam hb.le
  have hc_le := phiDenChosenLabel_le_multSum (h := h) hg hw hlam hb
  have hsp := gDenSpaceOfLabel_phiDenChosenLabel (h := h) hg hw hlam hb
  rw [phiDenWord_succ]
  refine denPsi_denPhi hg hn hwb hc_le fun j hj ↦ ?_
  rw [hsp] at hj
  exact getElem_phiDenWord_ne_top_of_lt_phiDenY hg hn hw hlam hb hj

/-- Weight additivity of $\Phi^{\mathrm{den}}_{g, h}$ on `Fin.snoc k' a`:
$g\mathrm{den}_h(\Phi^{\mathrm{den}}_{g, h}(w, \lambda)) = g\mathrm{den}_h(w) + |\lambda|$. -/
theorem gDen_phiDen_snoc {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n₀ + 1) {w : List ℕ} (hw : w ∈ multiPerms k')
    {lam : Fin a → ℕ} (hlam : lam ∈ boundedPartitions a (multSum k')) :
    gDen g h (phiDen k' g h w lam) = gDen g h w + partWeight lam := by
  have hsum_step : ∀ b, b ≤ a →
      gDen g h (phiDenWord k' g h b w lam) =
        gDen g h w + ∑ i : Fin b, phiDenChosenLabel k' g h i.1 w lam := by
    intro b
    induction b with
    | zero => intro _; simp [phiDenWord_zero]
    | succ b ih =>
      intro hb
      rw [gDen_phiDenWord_succ hg hn hw hlam (by omega : b < a), ih (by omega),
        Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
  have hperm := perm_map_phiDenChosenLabel_ofFn (h := h) hg hw hlam
  have hpart : (∑ i : Fin a, phiDenChosenLabel k' g h i.1 w lam) = partWeight lam := by
    have hsum_eq := hperm.sum_eq
    rw [List.sum_ofFn, ← partWeight_def] at hsum_eq
    simpa [Fin.sum_univ_def] using hsum_eq
  rw [phiDen_def, hsum_step a le_rfl, hpart]

end RecoveryAndStepWeight

/-! ### 2. Excedance Transition and Diagonal Partition Bounds (Lemma 2.10) -/

section ExcedanceAndDiagonal

/-- Single-step $g\mathrm{exc}_\ell$ transition along $\Phi^{\mathrm{den}}_{g, h}$. -/
theorem gExc_phiDenWord_succ {n₀ a g h l : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l)
    (hgl_ge : h ≤ g + l) (hgl_le : g + l ≤ n₀ + 1)
    {w : List ℕ} (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) {b : ℕ} (hb : b < a) :
    gExc g l (phiDenWord k' g h (b + 1) w lam) =
      if phiDenChosenLabel k' g h b w lam ≤
          gExc g l (phiDenWord k' g h b w lam) + deltaSum (Fin.snoc k' 0) l +
            gammaSum (Fin.snoc k' 0) g then
        gExc g l (phiDenWord k' g h b w lam)
      else gExc g l (phiDenWord k' g h b w lam) + 1 := by
  rw [phiDenWord_succ]
  exact gExc_denPhi hg hl hgl_ge hgl_le (phiDenWord_mem_multiPerms hg hw hlam hb.le)
    (phiDenChosenLabel_le_multSum hg hw hlam hb)

/-- Monotonicity of $g\mathrm{exc}_\ell(w^{(b)})$ in the step index `b ≤ a`. -/
theorem gExc_phiDenWord_mono {n₀ a g h l : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l)
    (hgl_ge : h ≤ g + l) (hgl_le : g + l ≤ n₀ + 1)
    {w : List ℕ} (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) {b₁ b₂ : ℕ} (h12 : b₁ ≤ b₂) (hb2 : b₂ ≤ a) :
    gExc g l (phiDenWord k' g h b₁ w lam) ≤ gExc g l (phiDenWord k' g h b₂ w lam) := by
  induction b₂ with
  | zero =>
    have h0 : b₁ = 0 := by omega
    rw [h0]
  | succ b₂ ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hstep : gExc g l (phiDenWord k' g h b₂ w lam) ≤
          gExc g l (phiDenWord k' g h (b₂ + 1) w lam) := by
        rw [gExc_phiDenWord_succ hg hl hgl_ge hgl_le hw hlam (by omega : b₂ < a)]
        split_ifs <;> omega
      exact (ih (by omega) (by omega)).trans hstep

/-- Cumulative excedance monotonicity
$g\mathrm{exc}_\ell(w) \le g\mathrm{exc}_\ell(\Phi^{\mathrm{den}}_{g, h}(w, \lambda))$. -/
theorem gExc_le_gExc_phiDen_snoc {n₀ a g h l : ℕ} {k' : Fin n₀ → ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l)
    (hgl_ge : h ≤ g + l) (hgl_le : g + l ≤ n₀ + 1)
    {w : List ℕ} (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) :
    gExc g l w ≤ gExc g l (phiDen k' g h w lam) := by
  simpa [phiDen_def, phiDenWord_zero] using
    gExc_phiDenWord_mono hg hl hgl_ge hgl_le hw hlam (Nat.zero_le a) le_rfl

/-- Diagonal partition threshold bounds for $\Phi^{\mathrm{den}}_{g, h}$: if
$s = g\mathrm{exc}_\ell(w)$ and $t = g\mathrm{exc}_\ell(\Phi^{\mathrm{den}}_{g, h}(w,
\lambda))$, then $\lambda_{t - s} \ge t + \delta_\ell + \gamma_g \ge \lambda_{t - s + 1}$. -/
theorem partDiagCond_phiDen_snoc {n₀ a g h l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hl : 1 ≤ l) (hgl_ge : h ≤ g + l) (hgl_le : g + l ≤ n₀ + 1)
    (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) :
    let w' := phiDen k' g h w lam
    PartDiagCond lam (gExc g l w' - gExc g l w)
      (gExc g l w' + deltaSum (Fin.snoc k' a) l + gammaSum (Fin.snoc k' a) g) := by
  dsimp only
  rw [Nat.add_assoc]
  set m' := multSum k'
  set t := gExc g l (phiDen k' g h w lam)
  set s := gExc g l w
  set κ := deltaSum (Fin.snoc k' a) l + gammaSum (Fin.snoc k' a) g
  have hδ : deltaSum (Fin.snoc k' a) l = deltaSum (Fin.snoc k' 0) l :=
    deltaSum_snoc_eq k' a 0 (by omega)
  have hγ : gammaSum (Fin.snoc k' a) g = gammaSum (Fin.snoc k' 0) g :=
    gammaSum_snoc_eq k' a 0 g
  have hanti : Antitone lam := (mem_boundedPartitions_iff.mp hlam).1
  let lbl : ℕ → ℕ := fun b ↦ phiDenChosenLabel k' g h b w lam
  let wbFn : ℕ → List ℕ := fun b ↦ phiDenWord k' g h b w lam
  let ybFn : ℕ → ℕ := fun b ↦ phiDenY k' g h b w lam
  have hperm : ((List.finRange a).map fun i : Fin a ↦ lbl i.1).Perm (List.ofFn lam) :=
    perm_map_phiDenChosenLabel_ofFn hg hw hlam
  let incSet : Finset (Fin a) :=
    Finset.univ.filter fun b : Fin a ↦ gExc g l (wbFn b.1) + κ < lbl b.1
  have hinc_step (b : Fin a) :
      gExc g l (wbFn (b.1 + 1)) = gExc g l (wbFn b.1) + if b ∈ incSet then 1 else 0 := by
    change gExc g l (phiDenWord k' g h (b.1 + 1) w lam) =
      gExc g l (wbFn b.1) + if b ∈ incSet then 1 else 0
    rw [gExc_phiDenWord_succ hg hl hgl_ge hgl_le hw hlam b.2]
    change (if lbl b.1 ≤ gExc g l (wbFn b.1) + deltaSum (Fin.snoc k' 0) l +
        gammaSum (Fin.snoc k' 0) g then
        gExc g l (wbFn b.1) else gExc g l (wbFn b.1) + 1) = _
    simp only [incSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hδ, ← hγ, Nat.add_assoc]
    split_ifs <;> omega
  have hcard_inc : incSet.card = t - s := by
    have hsum : ∀ m, m ≤ a →
        gExc g l (wbFn m) =
          s + (Finset.univ.filter fun b : Fin a ↦ b.1 < m ∧ b ∈ incSet).card := by
      intro m
      induction m with
      | zero => intro _; simp [wbFn, phiDenWord_zero, s]
      | succ m ih =>
        intro hm
        have hm' : m < a := by omega
        rw [hinc_step ⟨m, hm'⟩, ih (by omega), Nat.add_assoc]
        congr 1
        have hflt : (Finset.univ.filter fun b : Fin a ↦ b.1 < m + 1 ∧ b ∈ incSet) =
            (Finset.univ.filter fun b : Fin a ↦ b.1 < m ∧ b ∈ incSet) ∪
              if ⟨m, hm'⟩ ∈ incSet then {⟨m, hm'⟩} else ∅ := by
          ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hmem : ⟨m, hm'⟩ ∈ incSet
          · simp only [hmem, ite_true, Finset.mem_singleton]
            exact ⟨fun ⟨hlt, hb⟩ ↦
                (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h ↦ Or.inl ⟨h, hb⟩)
                  (fun h ↦ Or.inr (Fin.ext h)),
              fun h ↦ h.elim (fun ⟨hlt, hb⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hb⟩)
                (fun heq ↦ ⟨heq ▸ Nat.lt_succ_self m, heq ▸ hmem⟩)⟩
          · simp only [hmem, ite_false, Finset.notMem_empty, or_false]
            refine ⟨fun ⟨hlt, hb⟩ ↦ ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) ?_, hb⟩,
              fun ⟨hlt, hb⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hb⟩⟩
            intro heq; exact hmem ((Fin.ext heq : b = ⟨m, hm'⟩) ▸ hb)
        rw [hflt, Finset.card_union_of_disjoint]
        · split_ifs <;> simp
        · rw [Finset.disjoint_left]; intro b hb1 hb2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1
          split_ifs at hb2
          · rw [Finset.mem_singleton] at hb2; subst hb2; dsimp at hb1; omega
          · simp at hb2
    have ha := hsum a le_rfl
    have hflt_a : (Finset.univ.filter fun b : Fin a ↦ b.1 < a ∧ b ∈ incSet) = incSet := by
      ext b; simp
    rw [hflt_a] at ha
    change t = s + incSet.card at ha; omega
  have hge_inc : ∀ b ∈ incSet, t + κ ≤ lbl b.1 := by
    have hanti_inc : ∀ b₁ b₂ : Fin a, b₁ ∈ incSet → b₂ ∈ incSet → b₁.1 < b₂.1 →
        lbl b₂.1 ≤ lbl b₁.1 := by
      intro b₁ b₂ hb1 _ h12
      have hb1_gt : gExc g l (wbFn b₁.1) + κ < lbl b₁.1 := (Finset.mem_filter.mp hb1).2
      have hwb1 := phiDenWord_mem_multiPerms (h := h) hg hw hlam b₁.2.le
      have hyb1 := phiDenY_bounds (h := h) hg hw hlam b₁.2
      have hcard_S :=
        card_gExcpSet_le_gExc_add_deltaSum (h := h) hgl_ge (by omega : l ≤ n₀ + 1) hwb1
      have hb1_gt_S :
          (gExcpSet g h (wbFn b₁.1)).card + gammaSum (Fin.snoc k' 0) g < lbl b₁.1 := by
        dsimp only [κ, wbFn] at hb1_gt ⊢
        rw [hδ, hγ] at hb1_gt
        omega
      have hrem_sub : phiDenRem k' g h b₂.1 w lam ≤ phiDenRem k' g h b₁.1 w lam := by
        have hstep : ∀ d : ℕ, b₁.1 + d ≤ a →
            phiDenRem k' g h (b₁.1 + d) w lam ≤ phiDenRem k' g h b₁.1 w lam := by
          intro d
          induction d with
          | zero => intro _; exact le_rfl
          | succ d ih =>
            intro hd
            rw [← Nat.add_assoc, phiDenRem_succ]
            exact (Multiset.erase_le _ _).trans (ih (by omega))
        simpa [Nat.add_sub_cancel' h12.le] using hstep (b₂.1 - b₁.1) (by omega)
      have hmem_b1 : lbl b₂.1 ∈ phiDenRem k' g h b₁.1 w lam :=
        Multiset.mem_of_le hrem_sub (phiDenChosenLabel_mem_rem hg hw hlam b₂.2)
      have hpre : ∃ r ∈ Finset.Icc 1 (m' + 1), gDenLabel k' g h (wbFn b₁.1) r = lbl b₂.1 := by
        have hsub_rem := phiDenRem_le_of_mem_boundedPartitions hlam g h b₁.1 w _ hmem_b1
        rw [← image_Icc_gDenLabel hg hwb1] at hsub_rem
        exact Finset.mem_image.mp hsub_rem
      obtain ⟨r, hrI, hr_eq⟩ := hpre
      obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hrI
      have hry : r ≤ ybFn b₁.1 := phiDenY_ge_of_mem_rem hg hw hlam b₁.2 hr1 hr2
        (hr_eq.symm ▸ hmem_b1)
      exact hr_eq ▸ gDenLabel_ge_on_Icc_of_gt_card hg hwb1 hyb1.1 hyb1.2 hb1_gt_S r
        (Finset.mem_Icc.mpr ⟨hr1, hry⟩)
    intro b hb
    have hmax : ∃ b_max ∈ incSet, ∀ c ∈ incSet, c.1 ≤ b_max.1 := by
      have hne : incSet.Nonempty := ⟨b, hb⟩
      obtain ⟨b_max, hb_max, hsup⟩ := Finset.exists_mem_eq_sup incSet hne Fin.val
      refine ⟨b_max, hb_max, fun c hc ↦ ?_⟩
      rw [← hsup]; exact Finset.le_sup (f := Fin.val) hc
    obtain ⟨b_max, hb_max, hb_ge⟩ := hmax
    have ht_eq_succ : gExc g l (wbFn (b_max.1 + 1)) = t := by
      have hmono : ∀ m, b_max.1 + 1 ≤ m → m ≤ a →
          gExc g l (wbFn m) = gExc g l (wbFn (b_max.1 + 1)) := by
        intro m
        induction m with
        | zero => intro hle; omega
        | succ m ih =>
          intro hle hm
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact congrArg (gExc g l ∘ wbFn) heq.symm
          · have hm_not : ⟨m, by omega⟩ ∉ incSet := fun hm_in ↦ by
              have := hb_ge ⟨m, by omega⟩ hm_in; dsimp at this; omega
            rw [hinc_step ⟨m, by omega⟩, ite_eq_right hm_not, add_zero]
            exact ih (by omega) (by omega)
      exact (hmono a (by omega) le_rfl).symm
    have hbm_bound : t + κ ≤ lbl b_max.1 := by
      have hb_gt : gExc g l (wbFn b_max.1) + κ < lbl b_max.1 :=
        (Finset.mem_filter.mp hb_max).2
      have hsucc := hinc_step b_max
      rw [ite_eq_left hb_max, ht_eq_succ] at hsucc
      omega
    rcases eq_or_lt_of_le (hb_ge b hb) with heq | hlt
    · have : b = b_max := Fin.ext heq; subst this; exact hbm_bound
    · exact hbm_bound.trans (hanti_inc b b_max hb hb_max hlt)
  have hlt_not_inc : ∀ b : Fin a, b ∉ incSet → lbl b.1 ≤ t + κ := by
    intro b hb
    have hb_le : lbl b.1 ≤ gExc g l (wbFn b.1) + κ :=
      Nat.le_of_not_lt fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
    have hmono := gExc_phiDenWord_mono hg hl hgl_ge hgl_le hw hlam b.2.le le_rfl
    change gExc g l (wbFn b.1) ≤ t at hmono
    omega
  set d := t - s
  have hda : d ≤ a := by
    have : incSet.card ≤ a := (Finset.card_le_univ incSet).trans_eq (Fintype.card_fin a)
    omega
  have hcountP_finRange (f : Fin a → ℕ) (p : ℕ → Bool) :
      ((List.finRange a).map f).countP p = (Finset.univ.filter fun i : Fin a ↦ p (f i)).card := by
    rw [List.countP_map]
    have hto : ((List.finRange a).filter (p ∘ f)).toFinset =
        Finset.univ.filter fun i : Fin a ↦ p (f i) := by
      ext i; simp [Function.comp]
    rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange a).filter _)]
    simp [List.countP_eq_length_filter]
  have hcount_ge : d ≤ (Finset.univ.filter fun i : Fin a ↦ t + κ ≤ lam i).card := by
    have hperm_cnt : (List.ofFn lam).countP (fun x ↦ decide (t + κ ≤ x)) =
        ((List.finRange a).map fun i : Fin a ↦ lbl i.1).countP (fun x ↦ decide (t + κ ≤ x)) :=
      hperm.symm.countP_eq _
    rw [List.ofFn_eq_map, hcountP_finRange, hcountP_finRange] at hperm_cnt
    simp only [decide_eq_true_eq] at hperm_cnt
    rw [hperm_cnt, ← hcard_inc]
    exact Finset.card_le_card fun b hb ↦ by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hge_inc b hb
  have hcount_lt : (Finset.univ.filter fun i : Fin a ↦ t + κ < lam i).card ≤ d := by
    have hperm_cnt : (List.ofFn lam).countP (fun x ↦ decide (t + κ < x)) =
        ((List.finRange a).map fun i : Fin a ↦ lbl i.1).countP (fun x ↦ decide (t + κ < x)) :=
      hperm.symm.countP_eq _
    rw [List.ofFn_eq_map, hcountP_finRange, hcountP_finRange] at hperm_cnt
    simp only [decide_eq_true_eq] at hperm_cnt
    rw [hperm_cnt, ← hcard_inc]
    refine Finset.card_le_card fun b hb ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    by_contra hnot
    exact absurd (hlt_not_inc b hnot) (not_le_of_gt hb)
  refine ⟨hda, fun hd1 ↦ ?_, fun hd2 ↦ ?_⟩
  · have hd_lt : d - 1 < a := by omega
    by_contra hlt
    have hlt' : lam ⟨d - 1, hd_lt⟩ < t + κ := Nat.lt_of_not_le hlt
    have hsub : (Finset.univ.filter fun i : Fin a ↦ t + κ ≤ lam i) ⊆
        Finset.univ.filter fun i : Fin a ↦ i.1 < d - 1 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hge
      have hi_ge : d - 1 ≤ i.1 := Nat.le_of_not_lt hge
      have := hanti (show (⟨d - 1, hd_lt⟩ : Fin a) ≤ i from hi_ge)
      omega
    have hcard_le := (Finset.card_le_card hsub).trans (by
      have hbij : (Finset.univ.filter fun i : Fin a ↦ i.1 < d - 1) =
          (Finset.Iio (d - 1)).attach.image fun x ↦
            ⟨x.1, (Finset.mem_Iio.mp x.2).trans hd_lt⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Iio]
        exact ⟨fun h ↦ ⟨i.1, h, Fin.ext rfl⟩, fun ⟨v, hv, h⟩ ↦ h ▸ hv⟩
      rw [hbij, Finset.card_image_of_injective _ fun x y h ↦ Subtype.ext (congrArg Fin.val h),
        Finset.card_attach, Nat.card_Iio])
    omega
  · by_contra hgt
    have hgt' : t + κ < lam ⟨d, hd2⟩ := Nat.lt_of_not_le hgt
    have hsub : (Finset.univ.filter fun i : Fin a ↦ i.1 ≤ d) ⊆
        Finset.univ.filter fun i : Fin a ↦ t + κ < lam i := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := hanti (show i ≤ (⟨d, hd2⟩ : Fin a) from hi)
      omega
    have hcard_ge := Finset.card_le_card hsub
    have hcard_le_d : d + 1 ≤ (Finset.univ.filter fun i : Fin a ↦ i.1 ≤ d).card := by
      have hbij : (Finset.univ.filter fun i : Fin a ↦ i.1 ≤ d) =
          (Finset.Iic d).attach.image fun x ↦
            ⟨x.1, (Nat.lt_succ_of_le (Finset.mem_Iic.mp x.2)).trans_le hd2⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Iic]
        exact ⟨fun h ↦ ⟨i.1, h, Fin.ext rfl⟩, fun ⟨v, hv, h⟩ ↦ h ▸ hv⟩
      rw [hbij, Finset.card_image_of_injective _ fun x y h ↦ Subtype.ext (congrArg Fin.val h),
        Finset.card_attach, Nat.card_Iic]
    omega

end ExcedanceAndDiagonal

/-! ### 3. Injectivity, Bundled Bijection (Theorem 2.1), and Generating Sums -/

section MainDenBijection

private lemma eq_of_antitone_perm_ofFn {a : ℕ} {f g : Fin a → ℕ}
    (hf : Antitone f) (hg : Antitone g) (hp : (List.ofFn f).Perm (List.ofFn g)) : f = g := by
  have hpf : (List.ofFn f).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun {x y} hxy ↦ hf hxy.le
  have hpg : (List.ofFn g).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun {x y} hxy ↦ hg hxy.le
  have heq : List.ofFn f = List.ofFn g :=
    hp.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) hpf hpg
  funext i
  have hi : i.1 < (List.ofFn f).length := by simp
  simpa using List.getElem_of_eq heq hi

private lemma phiDen_injective_aux {n₀ a g h : ℕ} {k' : Fin n₀ → ℕ}
    (hg : 1 ≤ g) (hn : max (g + 1) h ≤ n₀ + 1)
    {w₁ w₂ : List ℕ} (hw₁ : w₁ ∈ multiPerms k') (hw₂ : w₂ ∈ multiPerms k')
    {lam₁ lam₂ : Fin a → ℕ}
    (hlam₁ : lam₁ ∈ boundedPartitions a (multSum k'))
    (hlam₂ : lam₂ ∈ boundedPartitions a (multSum k'))
    (heq : phiDen k' g h w₁ lam₁ = phiDen k' g h w₂ lam₂) :
    w₁ = w₂ ∧ lam₁ = lam₂ := by
  have hrec : ∀ d, d ≤ a →
      phiDenWord k' g h (a - d) w₁ lam₁ = phiDenWord k' g h (a - d) w₂ lam₂ ∧
        ∀ j, a - d ≤ j → j < a →
          phiDenChosenLabel k' g h j w₁ lam₁ = phiDenChosenLabel k' g h j w₂ lam₂ := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨?_, fun j hj1 hj2 ↦ by omega⟩
      simpa [phiDen_def] using heq
    | succ d ih =>
      intro hd
      obtain ⟨hprev, hlbl⟩ := ih (by omega)
      have hb_lt : a - (d + 1) < a := by omega
      have hsucc_eq : a - (d + 1) + 1 = a - d := by omega
      have h1 := denPsi_phiDenWord_succ hg hn hw₁ hlam₁ hb_lt
      have h2 := denPsi_phiDenWord_succ hg hn hw₂ hlam₂ hb_lt
      rw [hsucc_eq] at h1 h2
      have hpair : (phiDenWord k' g h (a - (d + 1)) w₁ lam₁,
          phiDenChosenLabel k' g h (a - (d + 1)) w₁ lam₁) =
          (phiDenWord k' g h (a - (d + 1)) w₂ lam₂,
          phiDenChosenLabel k' g h (a - (d + 1)) w₂ lam₂) := by
        rw [← h1, ← h2, hprev]
      obtain ⟨hw_step, hlbl_step⟩ := Prod.ext_iff.mp hpair
      refine ⟨hw_step, fun j hj1 hj2 ↦ ?_⟩
      rcases eq_or_lt_of_le hj1 with rfl | hgt
      · exact hlbl_step
      · exact hlbl j (by omega) hj2
  obtain ⟨hw_raw, hlbl_all⟩ := hrec a le_rfl
  have hw_eq : w₁ = w₂ := by
    simpa [Nat.sub_self, phiDenWord_zero] using hw_raw
  subst hw_eq
  have hL_eq : ((List.finRange a).map fun i : Fin a ↦ phiDenChosenLabel k' g h i.1 w₁ lam₁) =
      ((List.finRange a).map fun i : Fin a ↦ phiDenChosenLabel k' g h i.1 w₁ lam₂) :=
    List.map_congr_left fun i _ ↦ hlbl_all i.1 (by omega) i.2
  have hperm₁₂ : (List.ofFn lam₁).Perm (List.ofFn lam₂) := by
    have hp1 := perm_map_phiDenChosenLabel_ofFn (h := h) hg hw₁ hlam₁
    have hp2 := perm_map_phiDenChosenLabel_ofFn (h := h) hg hw₁ hlam₂
    rw [hL_eq] at hp1
    exact hp1.symm.trans hp2
  exact ⟨rfl, eq_of_antitone_perm_ofFn (mem_boundedPartitions_iff.mp hlam₁).1
    (mem_boundedPartitions_iff.mp hlam₂).1 hperm₁₂⟩

/-- Bundled partition-insertion equivalence $\Phi^{\mathrm{den}}_{g, h}$ on `Fin.snoc k' a`:
$\mathfrak{S}_{M'} \times \mathcal{P}(a, m') \simeq \mathfrak{S}_{M' \cup \{n^a\}}$ when
`1 ≤ g` and `max (g + 1) h ≤ n₀ + 1`. -/
noncomputable def phiDenSnocEquiv {n₀ a g h : ℕ} (k' : Fin n₀ → ℕ) (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n₀ + 1) :
    {w : List ℕ // w ∈ multiPerms k'} ×
      {lam : Fin a → ℕ // lam ∈ boundedPartitions a (multSum k')} ≃
    {u : List ℕ // u ∈ multiPerms (Fin.snoc k' a)} :=
  Equiv.ofBijective
    (fun p ↦ ⟨phiDen k' g h p.1.1 p.2.1, phiDen_mem_multiPerms hg p.1.2 p.2.2⟩)
    (Fintype.bijective_iff_injective_and_card _ |>.mpr
      ⟨fun p₁ p₂ h' ↦ by
        obtain ⟨hw, hlam⟩ := phiDen_injective_aux hg hn p₁.1.2 p₂.1.2 p₁.2.2 p₂.2.2
          (Subtype.ext_iff.mp h')
        exact Prod.ext (Subtype.ext hw) (Subtype.ext hlam),
       by
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
          card_boundedPartitions, card_multiPerms_snoc]⟩)

/-- Coercion evaluation of `phiDenSnocEquiv`. -/
@[simp, grind =]
theorem phiDenSnocEquiv_apply_coe {n₀ a g h : ℕ} (k' : Fin n₀ → ℕ) (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n₀ + 1)
    (p : {w : List ℕ // w ∈ multiPerms k'} ×
      {lam : Fin a → ℕ // lam ∈ boundedPartitions a (multSum k')}) :
    ((phiDenSnocEquiv k' hg hn p :
        {u : List ℕ // u ∈ multiPerms (Fin.snoc k' a)}) : List ℕ) =
      phiDen k' g h p.1.1 p.2.1 := rfl

private lemma deltaSum_snoc_initMults {n : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) (l : ℕ) :
    deltaSum (Fin.snoc (initMults k) (lastMult k)) l = deltaSum k l := by
  obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
  have hsnoc : Fin.snoc (initMults k) (lastMult k) = k := by
    rw [← Fin.snoc_init_self k, initMults_snoc, lastMult_snoc]
  rw [hsnoc]

private lemma gammaSum_snoc_initMults {n : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) (g : ℕ) :
    gammaSum (Fin.snoc (initMults k) (lastMult k)) g = gammaSum k g := by
  obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
  have hsnoc : Fin.snoc (initMults k) (lastMult k) = k := by
    rw [← Fin.snoc_init_self k, initMults_snoc, lastMult_snoc]
  rw [hsnoc]

/-- Bundled partition-insertion equivalence
$\Phi^{\mathrm{den}}_{g, h} : \mathfrak{S}_{M'} \times \mathcal{P}(k_n, m') \simeq
\mathfrak{S}_M$ for any multiset `k : Fin n → ℕ` with `1 ≤ g` and `max (g + 1) h ≤ n`. -/
noncomputable def phiDenEquiv {n g h : ℕ} (k : Fin n → ℕ) (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n) :
    {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))} ≃
    {u : List ℕ // u ∈ multiPerms k} :=
  (phiDenSnocEquiv (a := lastMult k) (h := h) (initMults k) hg
      (by have := le_max_left (g + 1) h; omega)).trans
    (Equiv.subtypeEquivRight fun _ ↦ by
      rw [multiPerms_snoc_initMults k (by have := le_max_left (g + 1) h; omega)])

/-- Coercion evaluation of `phiDenEquiv`. -/
@[simp, grind =]
theorem phiDenEquiv_apply_coe {n g h : ℕ} (k : Fin n → ℕ) (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n)
    (p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))}) :
    ((phiDenEquiv k hg hn p : {u : List ℕ // u ∈ multiPerms k}) : List ℕ) =
      phiDen (initMults k) g h p.1.1 p.2.1 := rfl

/-- Weight additivity $g\mathrm{den}_h(\Phi^{\mathrm{den}}_{g, h}(w, \lambda)) =
g\mathrm{den}_h(w) + |\lambda|$ for `phiDenEquiv`. -/
theorem gDen_phiDenEquiv {n g h : ℕ} (k : Fin n → ℕ) (hg : 1 ≤ g) (hn : max (g + 1) h ≤ n)
    (p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))}) :
    gDen g h (phiDenEquiv k hg hn p).1 = gDen g h p.1.1 + partWeight p.2.1 := by
  have hmax : max (g + 1) h ≤ n - 1 + 1 := by
    have := le_max_left (g + 1) h; omega
  rw [phiDenEquiv_apply_coe]
  exact gDen_phiDen_snoc hg hmax p.1.2 p.2.2

/-- Excedance monotonicity $g\mathrm{exc}_\ell(w) \le
g\mathrm{exc}_\ell(\Phi^{\mathrm{den}}_{g, h}(w, \lambda))$ for `phiDenEquiv`. -/
theorem gExc_le_gExc_phiDenEquiv {n g h l : ℕ} (k : Fin n → ℕ) (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n) (hl : 1 ≤ l) (hgl_ge : h ≤ g + l) (hgl_le : g + l ≤ n)
    (p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))}) :
    gExc g l p.1.1 ≤ gExc g l (phiDenEquiv k hg hn p).1 := by
  rw [phiDenEquiv_apply_coe]
  exact gExc_le_gExc_phiDen_snoc hg hl hgl_ge (by omega) p.1.2 p.2.2

/-- Diagonal partition threshold condition
$\lambda_{t - s} \ge t + \delta_\ell + \gamma_g \ge \lambda_{t - s + 1}$ for `phiDenEquiv`. -/
theorem partDiagCond_phiDenEquiv {n g h l : ℕ} (k : Fin n → ℕ) (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n) (hl : 1 ≤ l) (hgl_ge : h ≤ g + l) (hgl_le : g + l ≤ n)
    (p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))}) :
    PartDiagCond p.2.1
      (gExc g l (phiDenEquiv k hg hn p).1 - gExc g l p.1.1)
      (gExc g l (phiDenEquiv k hg hn p).1 + deltaSum k l + gammaSum k g) := by
  have hn1 : 1 ≤ n := by have := le_max_left (g + 1) h; omega
  have hcond := partDiagCond_phiDen_snoc hg hl hgl_ge (by omega) p.1.2 p.2.2
  dsimp only at hcond
  rw [deltaSum_snoc_initMults k hn1 l, gammaSum_snoc_initMults k hn1 g] at hcond
  rw [phiDenEquiv_apply_coe]
  exact hcond

/-- Explicit lower part inequality $\lambda_{t - s} \ge t + \delta_\ell + \gamma_g$ when
`1 ≤ t - s` for `phiDenEquiv`. -/
theorem thresh_le_part_phiDenEquiv {n g h l : ℕ} (k : Fin n → ℕ) (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n) (hl : 1 ≤ l) (hgl_ge : h ≤ g + l) (hgl_le : g + l ≤ n)
    (p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))})
    (h1 : 1 ≤ gExc g l (phiDenEquiv k hg hn p).1 - gExc g l p.1.1) :
    gExc g l (phiDenEquiv k hg hn p).1 + deltaSum k l + gammaSum k g ≤
      p.2.1 ⟨gExc g l (phiDenEquiv k hg hn p).1 - gExc g l p.1.1 - 1,
        by have := (partDiagCond_phiDenEquiv k hg hn hl hgl_ge hgl_le p).le; omega⟩ :=
  (partDiagCond_phiDenEquiv k hg hn hl hgl_ge hgl_le p).thresh_le h1

/-- Explicit upper part inequality $t + \delta_\ell + \gamma_g \ge \lambda_{t - s + 1}$ when
`t - s < lastMult k` for `phiDenEquiv`. -/
theorem part_le_thresh_phiDenEquiv {n g h l : ℕ} (k : Fin n → ℕ) (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n) (hl : 1 ≤ l) (hgl_ge : h ≤ g + l) (hgl_le : g + l ≤ n)
    (p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))})
    (h2 : gExc g l (phiDenEquiv k hg hn p).1 - gExc g l p.1.1 < lastMult k) :
    p.2.1 ⟨gExc g l (phiDenEquiv k hg hn p).1 - gExc g l p.1.1, h2⟩ ≤
      gExc g l (phiDenEquiv k hg hn p).1 + deltaSum k l + gammaSum k g :=
  (partDiagCond_phiDenEquiv k hg hn hl hgl_ge hgl_le p).le_thresh h2

/-- Unique characterization of $g\mathrm{exc}_\ell(\Phi^{\mathrm{den}}_{g, h}(w, \lambda)) = t$
by the diagonal threshold condition `PartDiagCond`. -/
theorem gExc_phiDenEquiv_eq_iff {n g h l : ℕ} (k : Fin n → ℕ) (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n) (hl : 1 ≤ l) (hgl_ge : h ≤ g + l) (hgl_le : g + l ≤ n)
    (p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))})
    (t : ℕ) :
    gExc g l (phiDenEquiv k hg hn p).1 = t ↔
      gExc g l p.1.1 ≤ t ∧
        PartDiagCond p.2.1 (t - gExc g l p.1.1) (t + (deltaSum k l + gammaSum k g)) := by
  have hd := partDiagCond_phiDenEquiv k hg hn hl hgl_ge hgl_le p
  rw [Nat.add_assoc] at hd
  exact eq_iff_partDiagCond (mem_boundedPartitions_iff.mp p.2.2).1
    (gExc_le_gExc_phiDenEquiv k hg hn hl hgl_ge hgl_le p) hd t

/-- Univariate generating-sum factorization induced by $\Phi^{\mathrm{den}}_{g, h}$ over any
commutative semiring `R`: when `1 ≤ g` and `max (g + 1) h ≤ n`,
$\sum_{u \in \mathfrak{S}_M} q^{g\mathrm{den}_h(u)} = \binom{m}{k_n}_q
\sum_{w' \in \mathfrak{S}_{M'}} q^{g\mathrm{den}_h(w')}$. -/
theorem sum_pow_gDen_eq_mul_qBinom {R : Type*} [CommSemiring R] (q : R) {n g h : ℕ}
    (k : Fin n → ℕ) (hg : 1 ≤ g) (hn : max (g + 1) h ≤ n) :
    (∑ u ∈ multiPerms k, q ^ gDen g h u) =
      QAnalogue.qBinom q (lastMult k + multSum (initMults k)) (lastMult k) *
        ∑ w' ∈ multiPerms (initMults k), q ^ gDen g h w' := by
  let e := phiDenEquiv k hg hn
  have hlhs : (∑ u ∈ multiPerms k, q ^ gDen g h u) =
      ∑ u : {u : List ℕ // u ∈ multiPerms k}, q ^ gDen g h u.1 :=
    (Finset.sum_coe_sort (multiPerms k) fun u ↦ q ^ gDen g h u).symm
  rw [hlhs, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  dsimp only [e]
  simp_rw [gDen_phiDenEquiv k hg hn, pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_coe_sort (multiPerms (initMults k)) (fun w' ↦ q ^ gDen g h w'),
    Finset.sum_coe_sort (boundedPartitions (lastMult k) (multSum (initMults k)))
      (fun lam ↦ q ^ partWeight lam),
    sum_pow_partWeight_eq_qBinom, mul_comm]

/-- Univariate generating-sum factorization on `Fin.snoc k' a` induced by
$\Phi^{\mathrm{den}}_{g, h}$. -/
theorem sum_pow_gDen_snoc_eq {R : Type*} [CommSemiring R] (q : R) {n₀ a g h : ℕ}
    (k' : Fin n₀ → ℕ) (hg : 1 ≤ g) (hn : max (g + 1) h ≤ n₀ + 1) :
    (∑ u ∈ multiPerms (Fin.snoc k' a), q ^ gDen g h u) =
      QAnalogue.qBinom q (a + multSum k') a * ∑ w' ∈ multiPerms k', q ^ gDen g h w' := by
  have h := sum_pow_gDen_eq_mul_qBinom q (Fin.snoc k' a) hg hn
  simpa [initMults_snoc, lastMult_snoc] using h

/-- Fiberwise univariate generating-sum identity induced by $\Phi^{\mathrm{den}}_{g, h}$ over any
commutative semiring `R`: for `1 ≤ g`, `1 ≤ l`, `h ≤ g + l`, `g + l ≤ n`, and `t : ℕ`, the
fiber sum of $q^{g\mathrm{den}_h(u)}$ over $g\mathrm{exc}_\ell(u) = t$ decomposes over $s \le t$
into lower-alphabet fibers times diagonal-constrained partition sums. -/
theorem sum_pow_gDen_filter_gExc_eq {R : Type*} [CommSemiring R] (q : R) {n g h l : ℕ}
    (k : Fin n → ℕ) (hg : 1 ≤ g) (hl : 1 ≤ l) (hgl_ge : h ≤ g + l) (hgl_le : g + l ≤ n)
    (t : ℕ) :
    (∑ u ∈ (multiPerms k).filter (fun u ↦ gExc g l u = t), q ^ gDen g h u) =
      ∑ s ∈ Finset.Iic t,
        (∑ w' ∈ (multiPerms (initMults k)).filter (fun w' ↦ gExc g l w' = s),
          q ^ gDen g h w') *
        (∑ lam ∈ (boundedPartitions (lastMult k) (multSum (initMults k))).filter
            (fun lam ↦ PartDiagCond lam (t - s) (t + (deltaSum k l + gammaSum k g))),
          q ^ partWeight lam) := by
  have hn : max (g + 1) h ≤ n := max_le (by omega) (by omega)
  let κ := deltaSum k l + gammaSum k g
  let e := phiDenEquiv k hg hn
  have hlhs :
      (∑ u ∈ (multiPerms k).filter (fun u ↦ gExc g l u = t), q ^ gDen g h u) =
        ∑ u : {u : List ℕ // u ∈ multiPerms k},
          if gExc g l u.1 = t then q ^ gDen g h u.1 else 0 := by
    rw [Finset.sum_filter, ← Finset.sum_coe_sort (multiPerms k)]
  rw [hlhs, ← Equiv.sum_comp e]
  have hpull :
      (∑ p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
          {lam : Fin (lastMult k) → ℕ //
            lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))},
        if gExc g l (e p).1 = t then q ^ gDen g h (e p).1 else 0) =
        ∑ w' ∈ multiPerms (initMults k),
          if gExc g l w' ≤ t then
            q ^ gDen g h w' *
              ∑ lam ∈ (boundedPartitions (lastMult k) (multSum (initMults k))).filter
                  (fun lam ↦ PartDiagCond lam (t - gExc g l w') (t + κ)),
                q ^ partWeight lam
          else 0 := by
    rw [Fintype.sum_prod_type]
    dsimp only [e, κ]
    simp_rw [gExc_phiDenEquiv_eq_iff k hg hn hl hgl_ge hgl_le _ t, gDen_phiDenEquiv k hg hn,
      pow_add]
    rw [← Finset.sum_coe_sort (multiPerms (initMults k))]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    by_cases hle : gExc g l w'.1 ≤ t
    · simp only [hle, true_and, ite_true, Finset.mul_sum, Finset.sum_filter,
        ← Finset.sum_coe_sort (boundedPartitions (lastMult k) (multSum (initMults k)))]
      exact Finset.sum_congr rfl fun lam _ ↦ by split_ifs <;> simp
    · simp [hle]
  rw [hpull, ← Finset.sum_filter]
  let W := (multiPerms (initMults k)).filter (fun w' ↦ gExc g l w' ≤ t)
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := W) (t := Finset.Iic t) (g := gExc g l)
    (fun w' hw' ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp hw').2)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ t := Finset.mem_Iic.mp hs
  have hfib : W.filter (fun w' ↦ gExc g l w' = s) =
      (multiPerms (initMults k)).filter (fun w' ↦ gExc g l w' = s) := by
    ext w'
    simp only [W, Finset.mem_filter]
    exact ⟨fun ⟨⟨hm, _⟩, heq⟩ ↦ ⟨hm, heq⟩, fun ⟨hm, heq⟩ ↦ ⟨⟨hm, heq ▸ hs_le⟩, heq⟩⟩
  rw [hfib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w' hw' ↦ by
    rw [(Finset.mem_filter.mp hw').2]

end MainDenBijection

end Papers.arxiv_2601_20201
