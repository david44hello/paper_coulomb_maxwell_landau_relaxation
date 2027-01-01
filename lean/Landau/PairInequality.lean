-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem pair_inequality {n : ℕ} {S : Flow n} {t : ℝ} (p : ReversiblePair S t)
    {f : Field n} (hf : Density (πN n) f) (hm : MemLp f 2 (πN n))
    (hl : MemLp (fun x => log (f x)) 2 (πN n)) (ha : awayZero f)
    (scalar : ∀ {a b : ℝ}, 0 < a → 0 < b →
       4 * ((√a - √b)*(√a - √b)) ≤ (a-b)*(log a-log b)) :
    4 * increment S t (fun x => √(f x)) (fun x => √(f x)) ≤
      increment S t f (fun x => log (f x)) := by
  obtain ⟨J, hfst, hsnd, hpair⟩ := p
  obtain ⟨a, ha₀, haf⟩ := ha
  have hpos : ∀ᵐ x ∂πN n, 0 < f x :=
    haf.mono fun _ hx => ha₀.trans_le hx
  have h₁ : ∀ᵐ z ∂J, 0 < f z.1 :=
    hfst.quasiMeasurePreserving.ae hpos
  have h₂ : ∀ᵐ z ∂J, 0 < f z.2 :=
    hsnd.quasiMeasurePreserving.ae hpos
  have hr := square_root_mem hf
  obtain ⟨hiLog, heLog⟩ := hpair f (fun x => log (f x)) hm hl
  obtain ⟨hiRoot, heRoot⟩ :=
    hpair (fun x => √(f x)) (fun x => √(f x)) hr hr
  have hle :
      (∫ z, (4 : ℝ) * ((√(f z.1) - √(f z.2)) *
        (√(f z.1) - √(f z.2))) ∂J) ≤
      ∫ z, (f z.1 - f z.2) * (log (f z.1) - log (f z.2)) ∂J := by
    refine integral_mono_ae (hiRoot.const_mul (4 : ℝ)) hiLog ?_
    filter_upwards [h₁, h₂] with z hz₁ hz₂
    exact scalar hz₁ hz₂
  rw [integral_const_mul, heRoot, heLog] at hle
  linarith only [hle]

end Landau
