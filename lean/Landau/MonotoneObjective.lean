-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Resolvent

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {γ : ℝ}

theorem objective_mono {A B : Field n → ℝ≥0∞} {t : ℝ} {f g : Field n}
    (h : A g ≤ B g) : objective A t f g ≤ objective B t f g :=
  add_le_add le_rfl (mul_le_mul_right h _)

theorem Resolves.minimum {A : Field n → ℝ≥0∞} {t : ℝ} {f u : Field n}
    (h : Resolves A t f u) (v : Field n) (hv : MemLp v 2 (πN n)) :
    objective A t f u ≤ objective A t f v :=
  le_self_add.trans (h.2.2 v hv)

theorem Resolves.finite_form {A : Field n → ℝ≥0∞} {t : ℝ} {f u : Field n}
    (h : Resolves A t f u) (ht : 0 < t) : A u ≠ ⊤ := by
  intro he
  apply h.2.1
  rw [objective,he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne',add_top]

theorem singular_dominates (hg : γ ≤ 0) {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) 1)
    (x : Field n) : regularForm γ ε x ≤ form γ x := by
  rw [(monotone_form hg x).2]
  exact le_iSup (fun s : Ioc (0:ℝ) 1 => regularForm γ s.val x) ⟨ε,hε⟩

theorem objective_sup (hg : γ ≤ 0) (t : ℝ) (f x : Field n) :
    objective (form γ) t f x = ⨆ k, objective (regularForm γ (level k)) t f x := by
  have hm := monotone_form hg x
  have hq : form γ x = ⨆ k, regularForm γ (level k) x := by
    rw [hm.2]
    apply le_antisymm
    · apply iSup_le
      intro ε
      obtain ⟨k,hk⟩ := (level_tendsto.eventually
        (mem_nhdsWithin_of_mem_nhds
          (gt_mem_nhds ε.property.1 : Iio ε.val ∈ 𝓝 (0:ℝ)))).exists
      exact le_iSup_of_le k (hm.1 (level_range k) ε.property hk.le)
    · apply iSup_le
      intro k
      exact le_iSup (fun e : Ioc (0:ℝ) 1 => regularForm γ e.val x)
        ⟨level k,level_range k⟩
  unfold objective
  rw [hq, ENNReal.mul_iSup, ENNReal.add_iSup]

theorem gap_below_objective (hg : γ ≤ 0) {t : ℝ} {f : Field n}
    {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (hab : b ≤ a) {u v : Field n} (hu : Resolves (regularForm γ a) t f u)
    (hv : Resolves (regularForm γ b) t f v) :
    objective (regularForm γ a) t f u + eLpNorm (v-u) 2 (πN n)^2 ≤
      objective (regularForm γ b) t f v :=
  (hu.2.2 v hv.1).trans (objective_mono ((monotone_form hg v).1 hb ha hab))

end Landau
