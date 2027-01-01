-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TkSelf
public import Landau.TkTriangle
public import Landau.TkReal
public import Landau.TkCompact
public import Landau.TkContract
public import Landau.TkNorm
public import Landau.TkPair
public import Landau.TkIncrement
public import Landau.TkPolar
public import Landau.TkDiscrete
public import Landau.TkBound
public import Landau.TkSecant
public import Landau.TkObjective
public import Landau.TkYoung
public import Landau.TkSelect
public import Landau.TkMany
public import Landau.TkCoerce
public import Landau.TkEnergyCongr
public import Landau.TkGrid
public import Landau.TkEnergyBound
public import Landau.TkInitial
public import Landau.TkMove
public import Landau.TkFinite
public import Landau.EnergyProof
public import Landau.SlopeAssembly

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

private theorem orbit (hs : Generated Q S) (hf : MemLp f 2 (πN n)) (ht : 0 ≤ t) :
    MemLp (S t f) 2 (πN n) := (hs.contraction 2 (by norm_num) t ht f hf).1

private theorem compose (hs : Generated Q S) (hf : MemLp f 2 (πN n))
    (hs' : 0 ≤ s) (ht : 0 ≤ t) :
    S (s+t) f =ᵐ[πN n] S s (S t f) := by
  letI := gas_probability n
  exact hs.comp s t hs' ht f (hf.integrable one_le_two)

private theorem midpoint (hs : Generated Q S) (hf : MemLp f 2 (πN n))
    (a r : ℝ) (ha : 0 ≤ a) (hr : 0 < r) :
    2*curve S f (a+r) ≤ curve S f a + curve S f (a+2*r) := by
  have h₁ : 0 ≤ a/2 := by linarith
  have h₂ : 0 ≤ a/2+r := by linarith
  have he := norm_identity (orbit hs hf h₁) (orbit hs hf h₂)
  rw [orbit_pair hs hf h₁ h₁,orbit_pair hs hf h₂ h₂,orbit_pair hs hf h₁ h₂,
    show a/2+a/2=a by ring,show a/2+r+(a/2+r)=a+2*r by ring,
    show a/2+(a/2+r)=a+r by ring] at he
  exact sub_nonneg.mp (he ▸ sq_nonneg _)

private theorem inc_curve (hs : Generated Q S) (hf : MemLp f 2 (πN n))
    (ht : 0 ≤ t) (hh : 0 ≤ h) :
    increment S h (S t f) (S t f) = curve S f (t+t) - curve S f (t+t+h) := by
  rw [inc_pair (orbit hs hf ht) (orbit hs hf ht) (orbit hs (orbit hs hf ht) hh),
      orbit_pair hs hf ht ht,show t+t+h=h+t+t by ring,← orbit_pair hs hf (add_nonneg hh ht) ht]
  congr 1
  apply integral_congr_ae
  filter_upwards [compose hs hf hh ht] with x hx
  rw [hx]

private theorem mono_pair (th : MarkovTheory) (hs : Generated Q S)
    (hf : MemLp f 2 (πN n)) (hh : 0 < h) :
    0 ≤ curve S f h - curve S f (h+h) := by
  have ht : 0 ≤ h/2 := by linarith
  have hi := inc_curve hs hf ht hh.le
  rw [show h/2+h/2=h by ring] at hi
  rw [← hi]
  obtain ⟨J,_,_,he⟩ := th.pair hs h hh
  have hv := orbit hs hf ht
  have hx := (he _ _ hv hv).2
  have hn : 0 ≤ 2 * increment S h (S (h/2) f) (S (h/2) f) := by
    rw [← hx]
    exact integral_nonneg fun x => mul_self_nonneg _
  linarith

private theorem orbit_energy (th : MarkovTheory) (hs : Generated Q S)
    (hf : MemLp f 2 (πN n)) (hh : 0 < h) :
    Q (S h f) ≠ ⊤ ∧ (Q (S h f)).toReal ≤ (curve S f h - curve S f (h+h))/h := by
  refine form_estimate th hs (orbit hs hf hh.le) hh
    (div_nonneg (mono_pair th hs hf hh) hh.le) (fun k => ?_)
  rw [inc_curve hs hf hh.le (by positivity)]
  exact slope_lower _ (midpoint hs hf) hh k

private theorem evi (th : MarkovTheory) (hs : Generated Q S) : EVI Q S := by
  intro f hf h hh
  obtain ⟨hfin,hQ⟩ := orbit_energy th hs hf hh
  refine ⟨hfin,?_⟩
  intro v hv hq
  have ht := orbit hs hf hh.le
  have hb := cross_le th hs hh hf hv
  have hv' := increment_le hs hh hv hq
  rw [inc_pair hf hv ht, inc_pair hf hf ht] at hb
  rw [norm_identity ht hv, norm_identity hf hv, orbit_pair hs hf hh.le hh.le]
  have hq' := (le_div_iff₀ hh).mp hQ
  change _ ≤ curve S f h - curve S f (h+h) at hq'
  unfold curve at hq' ⊢
  linarith

end TimeStep

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

private theorem rev (f g : Field n) : distance f g = distance g f := ((distance_self f).2 g).1

private theorem dn (f g : Field n) : 0 ≤ distance f g := ((distance_self f).2 g).2

private theorem firm (hu : Resolves Q h f u) (hv : Resolves Q h g v) (hh : 0 < h)
    (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) :
    distance u v ≤ distance f g := by
  have ha := comparison hu hh hf hv.1 (hv.finite_form hh)
  have hb := comparison hv hh hg hu.1 (hu.finite_form hh)
  rw [rev v u] at ha
  exact le_of_sq_le_sq (by linarith only [ha,hb,four_points hf hg hu.1 hv.1]) (dn _ _)

private theorem iter_mem {J} (hj : Choose Q J) (hh : 0 < h)
    (hf : MemLp f 2 (πN n)) (k : ℕ) : MemLp ((J h)^[k] f) 2 (πN n) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hj h hh _ ih).1

private theorem iterate_close (hr : resolventLimit A Q) {J}
    {K : ℝ → ℝ → Field n → Field n} (hj : Choose Q J)
    (hk : ∀ ε ∈ Ioc (0:ℝ) 1, Choose (A ε) (K ε))
    (hh : 0 < h) (hf : MemLp f 2 (πN n)) {W : ℝ → Field n} (hw : Close W f)
    (m : ℕ) : Close (fun ε => (K ε h)^[m] (W ε)) ((J h)^[m] f) := by
  induction m with
  | zero => exact hw
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    let z := (J h)^[m] f
    have hz := iter_mem hj hh hf m
    have h₁ := hj h hh z hz
    have h₂ (ε : ℝ) (he : ε ∈ Ioc (0:ℝ) 1) := hk ε he h hh z hz
    have hc : Close (fun ε => K ε h z) (J h z) :=
      (near_iff h₁.1 (fun ε he => (h₂ ε he).1)).mpr (hr h hh z hz _ h₁ _ h₂)
    exact moving hz h₁.1 ih hc
      (fun ε he => (hk ε he h hh _ (ih.1 ε he)).1)
      (fun ε he => firm (hk ε he h hh _ (ih.1 ε he)) (h₂ ε he) hh (ih.1 ε he) hz)
      (fun _ _ _ => triangle)

private theorem step_estimate (hs : Generated Q S) (he : EVI Q S)
    {J} (hj : Choose Q J) (hf : MemLp f 2 (πN n)) (hq : Q f ≠ ⊤)
    (hh : 0 < h) (m : ℕ) :
    Q (S (m*h) f) ≠ ⊤ ∧
    distance (S (m*h) f) ((J h)^[m] f) ^ 2 + h * (Q (S (m*h) f)).toReal ≤ h * (Q f).toReal := by
  induction m with
  | zero =>
    simpa only [Nat.cast_zero,zero_mul,hs.start,Function.iterate_zero_apply,
      (distance_self f).1,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,le_refl,and_true] using hq
  | succ m ih =>
    have h₀ : (0:ℝ) ≤ m*h := by positivity
    have ho := orbit hs hf h₀
    have hjm := iter_mem hj hh hf m
    have hv := hj h hh _ hjm
    have a := he _ ho _ hh
    have b := a.2 _ hv.1 (hv.finite_form hh)
    have c := comparison hv hh hjm ho ih.1
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ h,Function.iterate_succ_apply']
    have heq := compose hs hf hh.le h₀
    rw [energy_congr hs (orbit hs hf (add_nonneg hh.le h₀)) (orbit hs ho hh.le) heq,
      distance_congr heq (EventuallyEq.rfl)]
    refine ⟨a.1,?_⟩
    linarith only [ih.2,b,c,sq_nonneg (distance (J h ((J h)^[m] f)) ((J h)^[m] f))]

end TimeStep

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

private theorem short_time (he : EVI Q S) (hs : Generated Q S)
    (hf : MemLp f 2 (πN n)) (hq : Q f ≠ ⊤)
    (ht : 0 ≤ t) (ht' : t ≤ h) {η : ℝ} (hη : 0 < η)
    (hb : h * (Q f).toReal ≤ η^2) : distance (S t f) f ≤ η := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [hs.start,(distance_self f).1]
    exact hη.le
  have ha := (he f hf t ht).2 f hf hq
  rw [(distance_self f).1] at ha
  apply le_of_sq_le_sq _ hη.le
  have h₁ := mul_le_mul_of_nonneg_right ht' (ENNReal.toReal_nonneg (a := Q f))
  have h₂ := mul_nonneg ht.le (ENNReal.toReal_nonneg (a := Q (S t f)))
  linarith

private theorem comparison_time (hs : Generated Q S) (he : EVI Q S)
    {J} (hj : Choose Q J) (hf : MemLp f 2 (πN n))
    (hu : MemLp u 2 (πN n)) (hq : Q u ≠ ⊤)
    (hh : 0 < h) {η : ℝ} (hη : 0 < η) (hb : h * (Q u).toReal ≤ η^2)
    (k : ℕ) (ht : k*h ≤ t) (ht' : t - k*h ≤ h) :
    distance (S t f) ((J h)^[k] u) ≤ distance f u + 2*η := by
  have hk : (0:ℝ) ≤ k*h := by positivity
  have hδ := sub_nonneg.mpr ht
  have h₁ := short_time he hs hu hq hδ ht' hη hb
  have h₂ := contract hs hk (orbit hs hu hδ) hu
  have hm : S t u =ᵐ[πN n] S (k*h) (S (t-k*h) u) := by
    simpa only [add_sub_cancel] using compose hs hu hk hδ
  rw [← distance_congr hm (EventuallyEq.rfl)] at h₂
  have h₃ := (step_estimate hs he hj hu hq hh k).2
  have h₄ : distance (S (k*h) u) ((J h)^[k] u) ≤ η :=
    le_of_sq_le_sq ((le_add_of_nonneg_right
      (mul_nonneg hh.le ENNReal.toReal_nonneg)).trans (h₃.trans hb)) hη.le
  have hv := iter_mem hj hh hu k
  have hs' := orbit hs hu (hk.trans ht)
  linarith only [triangle (orbit hs hf (hk.trans ht)) hs' hv,
    contract hs (hk.trans ht) hf hu, triangle hs' (orbit hs hu hk) hv, h₂.trans h₁,h₄]

private theorem near_data (th : MarkovTheory)
    (hs : Generated Q S) (hp : ∀ ε ∈ Ioc (0:ℝ) 1, Generated (A ε) (U ε))
    (hr : resolventLimit A Q) {J} (hj : Choose Q J)
    {K : ℝ → ℝ → Field n → Field n}
    (hk : ∀ ε ∈ Ioc (0:ℝ) 1, Choose (A ε) (K ε))
    (hf : MemLp f 2 (πN n)) {η : ℝ} (hη : 0 < η) :
    ∃ (u : Field n) (W : ℝ → Field n) (B : ℝ),
      0 < B ∧ MemLp u 2 (πN n) ∧ Q u ≠ ⊤ ∧ (Q u).toReal ≤ B ∧ distance u f < η ∧
      Close W u ∧ Bound A W B := by
  obtain ⟨s,ht,hu⟩ := initial_close hf (FormSlope.dense th hs f hf) hj hη
  let B := distance (fun _ => 1) f ^ 2 / s
  have hu' := hj s ht f hf
  have hb := initial_energy hf ht (EnergyProof.energy th hs).constants hu'
  let W := fun ε => K ε s f
  have hw ε he := hk ε he s ht f hf
  have hc : Close W (J s f) := (near_iff hu'.1 (fun ε he => (hw ε he).1)).mpr
    (hr s ht f hf _ hu' W hw)
  have h₁ : B ≤ B + 1 := by linarith
  refine ⟨_,W,B+1,by unfold B; positivity,hu'.1,hb.1,hb.2.trans h₁,hu,hc,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε he
  have hh := initial_energy hf ht (EnergyProof.energy th (hp ε he)).constants (hw ε he)
  exact ⟨hh.1,hh.2.trans h₁⟩

end TimeStep

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

private theorem uniform_from_resolvents (th : MarkovTheory)
    (hp : ∀ ε ∈ Ioc (0:ℝ) 1, Generated (A ε) (U ε))
    (hs : Generated Q S) (hr : resolventLimit A Q)
    {J} (hj : Choose Q J) {K : ℝ → ℝ → Field n → Field n}
    (hk : ∀ ε ∈ Ioc (0:ℝ) 1, Choose (A ε) (K ε))
    (f : Field n) (hf : MemLp f 2 (πN n)) : Uniform U S f := by
  intro T δ hT hδ
  let η := δ / 8
  have he : 0 < η := by unfold η; positivity
  obtain ⟨u,W,B,hB,hu,hq,hb,hclose,hW,hBW⟩ := near_data th hs hp hr hj hk hf he
  let h := η^2 / B
  have hh : 0 < h := by unfold h; positivity
  have hbound {b : ℝ} (hbb : b ≤ B) : h * b ≤ η^2 :=
    (mul_le_mul_of_nonneg_left hbb hh.le).trans_eq (div_mul_cancel₀ _ hB.ne')
  obtain ⟨m,hm⟩ := grid T h hT hh
  have hgrid := finite_grid (fun k ε => distance ((K ε h)^[k] (W ε)) ((J h)^[k] u))
    m he (fun k => (iterate_close hr hj hk hh hu hW k).2)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,hgrid,hBW,hW.2.eventually (gt_mem_nhds he)]
    with ε hε hc hQ hw
  intro t ht
  obtain ⟨k,hk',hl,hu'⟩ := hm t ht
  have hz := hW.1 ε hε
  have hp' := hp ε hε
  have ht' := ht.1
  have h₁ := comparison_time hs (evi th hs) hj hf hu hq hh he (hbound hb) k hl hu'
  have h₂ := comparison_time hp' (evi th hp') (hk ε hε) hf hz hQ.1 hh he
    (hbound hQ.2) k hl hu'
  have h₃ := triangle hf hu hz
  have hi := iter_mem hj hh hu k
  have hj' := iter_mem (hk ε hε) hh hz k
  have h₄ := triangle (orbit hp' hf ht') hj' hi
  have h₅ := triangle (orbit hp' hf ht') hi (orbit hs hf ht')
  rw [rev ((J h)^[k] u) (S t f)] at h₅
  rw [rev f u,rev u (W ε)] at h₃
  rw [rev f u] at h₁
  have hw' : distance (W ε) u < η := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,hclose,hw',hc k hk',show δ = 8*η by unfold η; ring]

/-- Strong convergence on compact time intervals from convergence of resolvents.
A common time grid compares both semigroups with iterated minimization. -/
theorem trotter_kato (th : MarkovTheory) (n : ℕ) : TrotterKato n := by
  intro A Q U S hp hs hq hr
  obtain ⟨J,hj⟩ := selection hq
  obtain ⟨K,hk⟩ := selection_many (fun ε he => (hp ε he).2) (fun _ => selection)
  have hg := fun ε he => (hp ε he).1
  exact strong_of_uniform hg hs (uniform_from_resolvents th hg hs hr hj hk)

end TimeStep

end Landau
