module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Petrukhin, "On Three-Valued
   Dependence-Like Logics", arXiv:2610.08293 (v1), https://arxiv.org/abs/2610.08293, DOI:
   https://doi.org/10.12775/LLP.2026.016. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08293.Invertibility

/-!
# Height-Preserving Weakening in **BSC** (Theorem 3.3, Part I)

This file formalizes the weakening half of Theorem 3.3 in Yaroslav Petrukhin, *"On Three-Valued
Dependence-Like Logics"* (`arXiv:2610.08293v1`), Section 3, following
Indrzejczak & Petrukhin (2024), Theorem 6.1:

- Exact height-preserving admissibility of the four weakening rules $(W\Rightarrow\mid)$,
  $(\Rightarrow W\mid)$, $(\mid W\Rightarrow)$, and $(\mid\Rightarrow W)$ in both the full
  bisequent calculus `BSCDeriv` (`bsc_weak_ll`, `bsc_weak_rl`, `bsc_weak_lr`, `bsc_weak_rr`) and
  the atomic-axiom calculus `BSCAtomicDeriv` (`bscAtomic_weak_ll`, `bscAtomic_weak_rl`,
  `bscAtomic_weak_lr`, `bscAtomic_weak_rr`).
-/

@[expose] public section

namespace Papers.arxiv_2610_08293

section WeakeningRules

variable {P : Type*}

private theorem multiset_cons_le_decomp {α : Type*} {A : α}
    {M₀ M₁ : Multiset α} (h : A ::ₘ M₀ ≤ M₁) :
    ∃ M₁', M₁ = A ::ₘ M₁' ∧ M₀ ≤ M₁' := by
  classical
  have hmem : A ∈ M₁ := Multiset.mem_of_le h (Multiset.mem_cons_self A M₀)
  refine ⟨M₁.erase A, (Multiset.cons_erase hmem).symm, ?_⟩
  rw [← Multiset.cons_erase hmem] at h
  exact (Multiset.cons_le_cons_iff A).mp h

/-- General multiset-monotonicity (exact height-preserving weakening) for `BSCDeriv`. -/
theorem bsc_weak_all {n : ℕ} {Γ₀ Δ₀ Φ₀ Ψ₀ Γ₁ Δ₁ Φ₁ Ψ₁ : Multiset (PropFormula P)}
    (hΓ : Γ₀ ≤ Γ₁) (hΔ : Δ₀ ≤ Δ₁) (hΦ : Φ₀ ≤ Φ₁) (hΨ : Ψ₀ ≤ Ψ₁)
    (hd : BSCDeriv n ((Γ₀, Δ₀), (Φ₀, Ψ₀))) :
    BSCDeriv n ((Γ₁, Δ₁), (Φ₁, Ψ₁)) := by
  generalize hB : ((Γ₀, Δ₀), (Φ₀, Ψ₀)) = B at hd
  induction hd generalizing Γ₀ Δ₀ Φ₀ Ψ₀ Γ₁ Δ₁ Φ₁ Ψ₁ with
  | ax hax =>
    subst hB
    refine BSCDeriv.ax ?_
    rcases hax with ⟨A, h1, h2⟩ | ⟨A, h1, h2⟩ | ⟨A, h1, h2⟩
    · exact Or.inl ⟨A, Multiset.mem_of_le hΓ h1, Multiset.mem_of_le hΨ h2⟩
    · exact Or.inr (Or.inl ⟨A, Multiset.mem_of_le hΓ h1, Multiset.mem_of_le hΔ h2⟩)
    · exact Or.inr (Or.inr ⟨A, Multiset.mem_of_le hΦ h1, Multiset.mem_of_le hΨ h2⟩)
  | negLeftLeft _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Γ₁', rfl, hΓ'⟩ := multiset_cons_le_decomp hΓ
    exact BSCDeriv.negLeftLeft (ih hΓ' hΔ hΦ ((Multiset.cons_le_cons_iff _).mpr hΨ) rfl)
  | negRightLeft _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Δ₁', rfl, hΔ'⟩ := multiset_cons_le_decomp hΔ
    exact BSCDeriv.negRightLeft (ih hΓ hΔ' ((Multiset.cons_le_cons_iff _).mpr hΦ) hΨ rfl)
  | negLeftRight _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Φ₁', rfl, hΦ'⟩ := multiset_cons_le_decomp hΦ
    exact BSCDeriv.negLeftRight (ih hΓ ((Multiset.cons_le_cons_iff _).mpr hΔ) hΦ' hΨ rfl)
  | negRightRight _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Ψ₁', rfl, hΨ'⟩ := multiset_cons_le_decomp hΨ
    exact BSCDeriv.negRightRight (ih ((Multiset.cons_le_cons_iff _).mpr hΓ) hΔ hΦ hΨ' rfl)
  | andLeftLeft _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Γ₁', rfl, hΓ'⟩ := multiset_cons_le_decomp hΓ
    exact BSCDeriv.andLeftLeft
      (ih ((Multiset.cons_le_cons_iff _).mpr ((Multiset.cons_le_cons_iff _).mpr hΓ'))
        hΔ hΦ hΨ rfl)
  | andRightLeft _ _ ih₁ ih₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Δ₁', rfl, hΔ'⟩ := multiset_cons_le_decomp hΔ
    exact BSCDeriv.andRightLeft
      (ih₁ hΓ ((Multiset.cons_le_cons_iff _).mpr hΔ') hΦ hΨ rfl)
      (ih₂ hΓ ((Multiset.cons_le_cons_iff _).mpr hΔ') hΦ hΨ rfl)
  | andLeftRight _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Φ₁', rfl, hΦ'⟩ := multiset_cons_le_decomp hΦ
    exact BSCDeriv.andLeftRight
      (ih hΓ hΔ ((Multiset.cons_le_cons_iff _).mpr ((Multiset.cons_le_cons_iff _).mpr hΦ'))
        hΨ rfl)
  | andRightRight _ _ ih₁ ih₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Ψ₁', rfl, hΨ'⟩ := multiset_cons_le_decomp hΨ
    exact BSCDeriv.andRightRight
      (ih₁ hΓ hΔ hΦ ((Multiset.cons_le_cons_iff _).mpr hΨ') rfl)
      (ih₂ hΓ hΔ hΦ ((Multiset.cons_le_cons_iff _).mpr hΨ') rfl)
  | orRightLeft _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Δ₁', rfl, hΔ'⟩ := multiset_cons_le_decomp hΔ
    exact BSCDeriv.orRightLeft
      (ih hΓ ((Multiset.cons_le_cons_iff _).mpr ((Multiset.cons_le_cons_iff _).mpr hΔ'))
        hΦ hΨ rfl)
  | orLeftLeft _ _ ih₁ ih₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Γ₁', rfl, hΓ'⟩ := multiset_cons_le_decomp hΓ
    exact BSCDeriv.orLeftLeft
      (ih₁ ((Multiset.cons_le_cons_iff _).mpr hΓ') hΔ hΦ hΨ rfl)
      (ih₂ ((Multiset.cons_le_cons_iff _).mpr hΓ') hΔ hΦ hΨ rfl)
  | orRightRight _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Ψ₁', rfl, hΨ'⟩ := multiset_cons_le_decomp hΨ
    exact BSCDeriv.orRightRight
      (ih hΓ hΔ hΦ ((Multiset.cons_le_cons_iff _).mpr ((Multiset.cons_le_cons_iff _).mpr hΨ'))
        rfl)
  | orLeftRight _ _ ih₁ ih₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Φ₁', rfl, hΦ'⟩ := multiset_cons_le_decomp hΦ
    exact BSCDeriv.orLeftRight
      (ih₁ hΓ hΔ ((Multiset.cons_le_cons_iff _).mpr hΦ') hΨ rfl)
      (ih₂ hΓ hΔ ((Multiset.cons_le_cons_iff _).mpr hΦ') hΨ rfl)
  | impRightLeft _ _ _ ih₁ ih₂ ih₃ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Δ₁', rfl, hΔ'⟩ := multiset_cons_le_decomp hΔ
    exact BSCDeriv.impRightLeft
      (ih₁ hΓ ((Multiset.cons_le_cons_iff _).mpr hΔ') ((Multiset.cons_le_cons_iff _).mpr hΦ) hΨ rfl)
      (ih₂ hΓ ((Multiset.cons_le_cons_iff _).mpr hΔ') ((Multiset.cons_le_cons_iff _).mpr hΦ) hΨ rfl)
      (ih₃ hΓ ((Multiset.cons_le_cons_iff _).mpr hΔ') ((Multiset.cons_le_cons_iff _).mpr hΦ) hΨ rfl)
  | impLeftLeft _ _ _ ih₁ ih₂ ih₃ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Γ₁', rfl, hΓ'⟩ := multiset_cons_le_decomp hΓ
    exact BSCDeriv.impLeftLeft
      (ih₁ ((Multiset.cons_le_cons_iff _).mpr ((Multiset.cons_le_cons_iff _).mpr hΓ'))
        hΔ hΦ hΨ rfl)
      (ih₂ hΓ' hΔ hΦ ((Multiset.cons_le_cons_iff _).mpr ((Multiset.cons_le_cons_iff _).mpr hΨ))
        rfl)
      (ih₃ ((Multiset.cons_le_cons_iff _).mpr hΓ') hΔ hΦ ((Multiset.cons_le_cons_iff _).mpr hΨ) rfl)
  | impLeftRight _ _ ih₁ ih₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Φ₁', rfl, hΦ'⟩ := multiset_cons_le_decomp hΦ
    exact BSCDeriv.impLeftRight
      (ih₁ hΓ ((Multiset.cons_le_cons_iff _).mpr hΔ) hΦ' hΨ rfl)
      (ih₂ hΓ hΔ ((Multiset.cons_le_cons_iff _).mpr hΦ') hΨ rfl)
  | impRightRight _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Ψ₁', rfl, hΨ'⟩ := multiset_cons_le_decomp hΨ
    exact BSCDeriv.impRightRight
      (ih ((Multiset.cons_le_cons_iff _).mpr hΓ) hΔ hΦ ((Multiset.cons_le_cons_iff _).mpr hΨ') rfl)

/-- **Theorem 3.3 ($(W\Rightarrow\mid)$)**: Height-preserving weakening on the left of the left
sequent in `BSCDeriv`. -/
theorem bsc_weak_ll {n : ℕ} {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCDeriv n ((Γ, Δ), (Φ, Ψ))) :
    BSCDeriv n ((X ::ₘ Γ, Δ), (Φ, Ψ)) :=
  bsc_weak_all (Multiset.le_cons_self Γ X) le_rfl le_rfl le_rfl hd

/-- **Theorem 3.3 ($(\Rightarrow W\mid)$)**: Height-preserving weakening on the right of the left
sequent in `BSCDeriv`. -/
theorem bsc_weak_rl {n : ℕ} {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCDeriv n ((Γ, Δ), (Φ, Ψ))) :
    BSCDeriv n ((Γ, X ::ₘ Δ), (Φ, Ψ)) :=
  bsc_weak_all le_rfl (Multiset.le_cons_self Δ X) le_rfl le_rfl hd

/-- **Theorem 3.3 ($(\mid W\Rightarrow)$)**: Height-preserving weakening on the left of the right
sequent in `BSCDeriv`. -/
theorem bsc_weak_lr {n : ℕ} {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCDeriv n ((Γ, Δ), (Φ, Ψ))) :
    BSCDeriv n ((Γ, Δ), (X ::ₘ Φ, Ψ)) :=
  bsc_weak_all le_rfl le_rfl (Multiset.le_cons_self Φ X) le_rfl hd

/-- **Theorem 3.3 ($(\mid\Rightarrow W)$)**: Height-preserving weakening on the right of the right
sequent in `BSCDeriv`. -/
theorem bsc_weak_rr {n : ℕ} {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCDeriv n ((Γ, Δ), (Φ, Ψ))) :
    BSCDeriv n ((Γ, Δ), (Φ, X ::ₘ Ψ)) :=
  bsc_weak_all le_rfl le_rfl le_rfl (Multiset.le_cons_self Ψ X) hd

/-- General multiset-monotonicity (exact height-preserving weakening) for `BSCAtomicDeriv`. -/
theorem bscAtomic_weak_all {n : ℕ} {Γ₀ Δ₀ Φ₀ Ψ₀ Γ₁ Δ₁ Φ₁ Ψ₁ : Multiset (PropFormula P)}
    (hΓ : Γ₀ ≤ Γ₁) (hΔ : Δ₀ ≤ Δ₁) (hΦ : Φ₀ ≤ Φ₁) (hΨ : Ψ₀ ≤ Ψ₁)
    (hd : BSCAtomicDeriv n ((Γ₀, Δ₀), (Φ₀, Ψ₀))) :
    BSCAtomicDeriv n ((Γ₁, Δ₁), (Φ₁, Ψ₁)) := by
  generalize hB : ((Γ₀, Δ₀), (Φ₀, Ψ₀)) = B at hd
  induction hd generalizing Γ₀ Δ₀ Φ₀ Ψ₀ Γ₁ Δ₁ Φ₁ Ψ₁ with
  | ax hax =>
    subst hB
    refine BSCAtomicDeriv.ax ?_
    rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
    · exact Or.inl ⟨p, Multiset.mem_of_le hΓ h1, Multiset.mem_of_le hΨ h2⟩
    · exact Or.inr (Or.inl ⟨p, Multiset.mem_of_le hΓ h1, Multiset.mem_of_le hΔ h2⟩)
    · exact Or.inr (Or.inr ⟨p, Multiset.mem_of_le hΦ h1, Multiset.mem_of_le hΨ h2⟩)
  | negLeftLeft _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Γ₁', rfl, hΓ'⟩ := multiset_cons_le_decomp hΓ
    exact BSCAtomicDeriv.negLeftLeft (ih hΓ' hΔ hΦ ((Multiset.cons_le_cons_iff _).mpr hΨ) rfl)
  | negRightLeft _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Δ₁', rfl, hΔ'⟩ := multiset_cons_le_decomp hΔ
    exact BSCAtomicDeriv.negRightLeft (ih hΓ hΔ' ((Multiset.cons_le_cons_iff _).mpr hΦ) hΨ rfl)
  | negLeftRight _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Φ₁', rfl, hΦ'⟩ := multiset_cons_le_decomp hΦ
    exact BSCAtomicDeriv.negLeftRight (ih hΓ ((Multiset.cons_le_cons_iff _).mpr hΔ) hΦ' hΨ rfl)
  | negRightRight _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Ψ₁', rfl, hΨ'⟩ := multiset_cons_le_decomp hΨ
    exact BSCAtomicDeriv.negRightRight (ih ((Multiset.cons_le_cons_iff _).mpr hΓ) hΔ hΦ hΨ' rfl)
  | andLeftLeft _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Γ₁', rfl, hΓ'⟩ := multiset_cons_le_decomp hΓ
    exact BSCAtomicDeriv.andLeftLeft
      (ih ((Multiset.cons_le_cons_iff _).mpr ((Multiset.cons_le_cons_iff _).mpr hΓ'))
        hΔ hΦ hΨ rfl)
  | andRightLeft _ _ ih₁ ih₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Δ₁', rfl, hΔ'⟩ := multiset_cons_le_decomp hΔ
    exact BSCAtomicDeriv.andRightLeft
      (ih₁ hΓ ((Multiset.cons_le_cons_iff _).mpr hΔ') hΦ hΨ rfl)
      (ih₂ hΓ ((Multiset.cons_le_cons_iff _).mpr hΔ') hΦ hΨ rfl)
  | andLeftRight _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Φ₁', rfl, hΦ'⟩ := multiset_cons_le_decomp hΦ
    exact BSCAtomicDeriv.andLeftRight
      (ih hΓ hΔ ((Multiset.cons_le_cons_iff _).mpr ((Multiset.cons_le_cons_iff _).mpr hΦ'))
        hΨ rfl)
  | andRightRight _ _ ih₁ ih₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Ψ₁', rfl, hΨ'⟩ := multiset_cons_le_decomp hΨ
    exact BSCAtomicDeriv.andRightRight
      (ih₁ hΓ hΔ hΦ ((Multiset.cons_le_cons_iff _).mpr hΨ') rfl)
      (ih₂ hΓ hΔ hΦ ((Multiset.cons_le_cons_iff _).mpr hΨ') rfl)
  | orRightLeft _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Δ₁', rfl, hΔ'⟩ := multiset_cons_le_decomp hΔ
    exact BSCAtomicDeriv.orRightLeft
      (ih hΓ ((Multiset.cons_le_cons_iff _).mpr ((Multiset.cons_le_cons_iff _).mpr hΔ'))
        hΦ hΨ rfl)
  | orLeftLeft _ _ ih₁ ih₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Γ₁', rfl, hΓ'⟩ := multiset_cons_le_decomp hΓ
    exact BSCAtomicDeriv.orLeftLeft
      (ih₁ ((Multiset.cons_le_cons_iff _).mpr hΓ') hΔ hΦ hΨ rfl)
      (ih₂ ((Multiset.cons_le_cons_iff _).mpr hΓ') hΔ hΦ hΨ rfl)
  | orRightRight _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Ψ₁', rfl, hΨ'⟩ := multiset_cons_le_decomp hΨ
    exact BSCAtomicDeriv.orRightRight
      (ih hΓ hΔ hΦ ((Multiset.cons_le_cons_iff _).mpr ((Multiset.cons_le_cons_iff _).mpr hΨ'))
        rfl)
  | orLeftRight _ _ ih₁ ih₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Φ₁', rfl, hΦ'⟩ := multiset_cons_le_decomp hΦ
    exact BSCAtomicDeriv.orLeftRight
      (ih₁ hΓ hΔ ((Multiset.cons_le_cons_iff _).mpr hΦ') hΨ rfl)
      (ih₂ hΓ hΔ ((Multiset.cons_le_cons_iff _).mpr hΦ') hΨ rfl)
  | impRightLeft _ _ _ ih₁ ih₂ ih₃ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Δ₁', rfl, hΔ'⟩ := multiset_cons_le_decomp hΔ
    exact BSCAtomicDeriv.impRightLeft
      (ih₁ hΓ ((Multiset.cons_le_cons_iff _).mpr hΔ') ((Multiset.cons_le_cons_iff _).mpr hΦ) hΨ rfl)
      (ih₂ hΓ ((Multiset.cons_le_cons_iff _).mpr hΔ') ((Multiset.cons_le_cons_iff _).mpr hΦ) hΨ rfl)
      (ih₃ hΓ ((Multiset.cons_le_cons_iff _).mpr hΔ') ((Multiset.cons_le_cons_iff _).mpr hΦ) hΨ rfl)
  | impLeftLeft _ _ _ ih₁ ih₂ ih₃ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Γ₁', rfl, hΓ'⟩ := multiset_cons_le_decomp hΓ
    exact BSCAtomicDeriv.impLeftLeft
      (ih₁ ((Multiset.cons_le_cons_iff _).mpr ((Multiset.cons_le_cons_iff _).mpr hΓ'))
        hΔ hΦ hΨ rfl)
      (ih₂ hΓ' hΔ hΦ ((Multiset.cons_le_cons_iff _).mpr ((Multiset.cons_le_cons_iff _).mpr hΨ))
        rfl)
      (ih₃ ((Multiset.cons_le_cons_iff _).mpr hΓ') hΔ hΦ ((Multiset.cons_le_cons_iff _).mpr hΨ) rfl)
  | impLeftRight _ _ ih₁ ih₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Φ₁', rfl, hΦ'⟩ := multiset_cons_le_decomp hΦ
    exact BSCAtomicDeriv.impLeftRight
      (ih₁ hΓ ((Multiset.cons_le_cons_iff _).mpr hΔ) hΦ' hΨ rfl)
      (ih₂ hΓ hΔ ((Multiset.cons_le_cons_iff _).mpr hΦ') hΨ rfl)
  | impRightRight _ ih =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨Ψ₁', rfl, hΨ'⟩ := multiset_cons_le_decomp hΨ
    exact BSCAtomicDeriv.impRightRight
      (ih ((Multiset.cons_le_cons_iff _).mpr hΓ) hΔ hΦ ((Multiset.cons_le_cons_iff _).mpr hΨ') rfl)

/-- Height-preserving weakening $(W\Rightarrow\mid)$ in `BSCAtomicDeriv`. -/
theorem bscAtomic_weak_ll {n : ℕ} {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (Φ, Ψ))) :
    BSCAtomicDeriv n ((X ::ₘ Γ, Δ), (Φ, Ψ)) :=
  bscAtomic_weak_all (Multiset.le_cons_self Γ X) le_rfl le_rfl le_rfl hd

/-- Height-preserving weakening $(\Rightarrow W\mid)$ in `BSCAtomicDeriv`. -/
theorem bscAtomic_weak_rl {n : ℕ} {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (Φ, Ψ))) :
    BSCAtomicDeriv n ((Γ, X ::ₘ Δ), (Φ, Ψ)) :=
  bscAtomic_weak_all le_rfl (Multiset.le_cons_self Δ X) le_rfl le_rfl hd

/-- Height-preserving weakening $(\mid W\Rightarrow)$ in `BSCAtomicDeriv`. -/
theorem bscAtomic_weak_lr {n : ℕ} {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (Φ, Ψ))) :
    BSCAtomicDeriv n ((Γ, Δ), (X ::ₘ Φ, Ψ)) :=
  bscAtomic_weak_all le_rfl le_rfl (Multiset.le_cons_self Φ X) le_rfl hd

/-- Height-preserving weakening $(\mid\Rightarrow W)$ in `BSCAtomicDeriv`. -/
theorem bscAtomic_weak_rr {n : ℕ} {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (Φ, Ψ))) :
    BSCAtomicDeriv n ((Γ, Δ), (Φ, X ::ₘ Ψ)) :=
  bscAtomic_weak_all le_rfl le_rfl le_rfl (Multiset.le_cons_self Ψ X) hd

end WeakeningRules

end Papers.arxiv_2610_08293
