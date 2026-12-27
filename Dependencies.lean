import Lean
/-! Follow project constants through types and proof bodies, including opaque
proofs. This checks which results are used by a named endpoint. Inspect its
statement in Audit.lean to see any hypotheses still present. -/
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let p ← importModules #[{module := `Polygon}] {} 0
  let mut idx : Std.HashMap Name Name := {}
  for mod in p.header.moduleNames, data in p.header.moduleData do
    unless (`Polygon).isPrefixOf mod do continue
    for key in data.constNames do
      idx := idx.insert key mod
  let analytic := `Polygon.HeatSample.ae_germs_on
  let minimal := `Polygon.HeatSample.minimal_card
  let intrinsic := `Polygon.HeatSample.indecomposable_equiv
  let band := `Polygon.Transfer.Shear.Core.Arms.AxisAt.band
  let transfer := `Polygon.HeatJetSpan.moment_zero
  let perimeter := `Polygon.Sharp.Perimeter.perimeter_coefficient
  let iterate := `Polygon.Transfer.NormalForm.Sectors.Mesh.course_family_ray
  let passage := `Polygon.Transfer.NormalForm.Sectors.Mesh.passage_packets
  let uniform := `Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.ProfileDisk.rapid_family
  let stationary := `Polygon.Transfer.NormalForm.Sectors.Mesh.orbit_stationary
  let plans : Array (Name × List Name) := #[
    (`Polygon.hear_near_regular, [
      `Polygon.exists_regular,
      `Polygon.all_rigidity,
      `Polygon.all_complete,
      `Polygon.hits_complete,
      `Polygon.Transfer.Shear.Core.Arms.all_hits,
      `Polygon.Transfer.Shear.Core.Arms.all_markings,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.hex_all_hits,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.physical_hits,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hex_hits,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hits,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.realizes,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.reads_at,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.active_at,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.fine_general,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.fine_hex,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.models,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hex_models,
      `Polygon.Transfer.NormalForm.Sectors.Hit.incidence,
      `Polygon.Transfer.NormalForm.Sectors.Hit.agree,
      `Polygon.Transfer.NormalForm.Sectors.Hit.Rigid.primitive,
      `Polygon.Transfer.NormalForm.Sectors.Hit.Rigid.related,
      `Polygon.Transfer.NormalForm.Sectors.Hit.Rigid.move,
      `Polygon.Transfer.NormalForm.Sectors.Hit.slot_time,
      `Polygon.Transfer.NormalForm.Sectors.Hit.blocks,
      `Polygon.Transfer.NormalForm.Sectors.Stage.resolve_family,
      `Polygon.Transfer.NormalForm.Sectors.Stage.focus,
      `Polygon.Transfer.NormalForm.Sectors.FamilyCurve.Follows.shift_iff,
      `Polygon.Transfer.NormalForm.Sectors.FamilyCurve.Follows.at_arm,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.Seed.hits_at,
      `Polygon.Transfer.NormalForm.Sectors.CornerPlan.Join.sample_fold,
      `Polygon.Transfer.NormalForm.Sectors.Stage.timeline,
      `Polygon.Transfer.NormalForm.Sectors.Hit.frequent_nonzero,
      `Polygon.Transfer.NormalForm.Sectors.Hit.rigid_general,
      `Polygon.Transfer.NormalForm.Sectors.Hit.rigid_hex,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.rapid,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Mass.transfer,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.expansion,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Clock.local_mass,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Registry.stitch,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Registry.integral,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.marked,
      `Polygon.Transfer.Shear.Mark.card,
      `Polygon.Transfer.NormalForm.Sectors.Mobile.varying_rate,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.Seed.Certified.profile]),
    (`Polygon.high_fixed, [
      `Polygon.all_complete,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.physical_hits,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hex_hits]),
    (`Polygon.hexagon_all_complete, [
      `Polygon.Transfer.NormalForm.Sectors.Unfold.hex_all_hits,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hex_hits,
      `Polygon.Transfer.NormalForm.Sectors.Stage.resolve_family,
      `Polygon.Transfer.NormalForm.Sectors.FamilyCurve.Follows.shift_iff,
      `Polygon.Transfer.NormalForm.Sectors.CornerPlan.Join.sample_fold]),
    (`Polygon.all_heat_range, [
      `Polygon.all_complete]),
    (`Polygon.all_germs, [
      `Polygon.Transfer.Shear.Core.Arms.all_hits,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.physical_hits,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hex_hits]),
    (`Polygon.HeatJetSpan.all_degrees, [
      `Polygon.Transfer.detects_all_degrees,
      `Polygon.Transfer.Shear.Core.Arms.all_scaled_tests,
      `Polygon.Transfer.Shear.Core.Arms.all_markings,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.physical_hits,
      `Polygon.Transfer.NormalForm.Sectors.Hit.incidence,
      `Polygon.Transfer.NormalForm.Sectors.CornerPlan.Join.sample_fold]),
    (`Polygon.support_complete, [
      `Polygon.hits_complete,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.tracked_general,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.tracked_hex,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Clock.index_eq,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Clock.local_mass,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.balance,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.marked,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.expansion,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Mass.transfer,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.rapid,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.physical_timed,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hex_timed,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.register,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Registry.stitch,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Registry.integral,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.Seed.Certified.profile,
      `Polygon.Transfer.NormalForm.Sectors.Mobile.varying_rate,
      `Polygon.Transfer.NormalForm.Sectors.Stage.timeline,
      `Polygon.Transfer.Shear.Mark.card,
      `Polygon.Transfer.Shear.Mark.invariant,
      `Polygon.Transfer.Shear.Core.Arms.ScaledData.generation]),
    (`Polygon.hexagon_hits_complete, [
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Clock.local_mass,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hex_timed,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.register,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Registry.stitch]),
    (`Polygon.Transfer.NormalForm.Sectors.Unfold.general_measured, [
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.measured,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.general,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.expansion,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Mass.transfer,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.rapid,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.Seed.Certified.profile,
      `Polygon.Transfer.NormalForm.Sectors.Mobile.varying_rate]),
    (`Polygon.Transfer.NormalForm.Sectors.Unfold.hexagon_measured, [
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.measured,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hex,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.expansion,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Mass.transfer,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.rapid]),
    (`Polygon.disk_complete, [
      `Polygon.Transfer.NormalForm.Sectors.PhysicalSamples.CoreSymbols.missing,
      `Polygon.Transfer.NormalForm.Sectors.HexSamples.CoreSymbols.missing,
      `Polygon.Transfer.NormalForm.Sectors.Mobile.Matching.compare,
      `Polygon.Transfer.NormalForm.Sectors.Mobile.OffAxis.rate,
      `Polygon.Transfer.NormalForm.Sectors.Drift.identity,
      `Polygon.Transfer.NormalForm.Sectors.HexSamples.closed_clock,
      `Polygon.Transfer.NormalForm.Sectors.PhysicalSamples.closed_clock,
      `Polygon.Transfer.NormalForm.Sectors.CornerPlan.Join.stationary,
      `Polygon.Transfer.NormalForm.Sectors.CornerPlan.Join.axis_derivative,
      `Polygon.Transfer.NormalForm.Sectors.Mobile.cyclic_expansion,
      `Polygon.Transfer.NormalForm.Sectors.Mobile.WindowData.strict,
      `Polygon.Transfer.NormalForm.Sectors.Seam.full_disk,
      `Polygon.Transfer.NormalForm.Sectors.FastPatch.one_power,
      `Polygon.Transfer.NormalForm.Sectors.CornerPlan.Spaced.gram_det,
      `Polygon.Transfer.NormalForm.Sectors.CornerPlan.Join.signed_flux,
      `Polygon.Transfer.NormalForm.Sectors.Mobile.AxisPartition.wrap_integral]),
    (`Polygon.hexagon_disk_complete, [
      `Polygon.Transfer.NormalForm.Sectors.HexDisks.matching,
      `Polygon.Transfer.NormalForm.Sectors.Mobile.value_sum_wrapped,
      `Polygon.Transfer.NormalForm.Sectors.Mobile.product_field]),
    (`Polygon.Transfer.NormalForm.Sectors.hexagon_registered_trace, [`Polygon.Transfer.NormalForm.Sectors.Mobile.amount_sum, `Polygon.Transfer.NormalForm.Sectors.Mobile.observed_trimmed,
      `Polygon.Transfer.NormalForm.Sectors.HexCurve.family_curves, `Polygon.Transfer.NormalForm.Sectors.mobile_double_meshes, `Polygon.Transfer.NormalForm.Sectors.Mesh.backTest]),
    (`Polygon.mobile_complete, [`Polygon.Transfer.NormalForm.Sectors.Mobile.observed_trimmed,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.back_slot_rate,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.backTest,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.actual_screen_decay,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.actual_front_decay,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.screen_family,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.wall_screen_tail,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.lifted_family,
      `Polygon.Transfer.NormalForm.Sectors.CornerPlan.Join.stationary,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.Center.Valid.mass_rate,
      `Polygon.Transfer.NormalForm.Sectors.Mobile.signed_integral,
      `Polygon.Transfer.NormalForm.Sectors.Mobile.amount_sum,
      `Polygon.Transfer.CircuitFamily.frozen_error, `Polygon.two_mode_diameter]),
    (`Polygon.hexagon_mobile_complete, [`Polygon.Transfer.NormalForm.Sectors.Mobile.symbol_sum]),
    (`Polygon.Transfer.NormalForm.Sectors.Mesh.mobile_slot_rate,
      [`Polygon.Transfer.NormalForm.Sectors.Mesh.mobile_initial_pairs,
       `Polygon.Transfer.NormalForm.Sectors.Mesh.passage_scaled]),
    (`Polygon.triangle_germs, [analytic, minimal, intrinsic]),
    (`Polygon.square_germs, [analytic, minimal, intrinsic]),
    (`Polygon.block_germs, [analytic, minimal, intrinsic]),
    (`Polygon.HeatJetSpan.axis_span_with_constants, [band, transfer]),
    (`Polygon.Sharp.Perimeter.heat_distinguishes, [perimeter]),
    (passage, [iterate, uniform]),
    (`Polygon.ShapeRate.curve_rate, [`Polygon.ShapeRate.coeff_curve_jet,
      `Polygon.Tail.line_rates, `Polygon.ShapeRate.jet_line_rate]),
    (`Polygon.ShapeRate.curve_expansion, [`Polygon.ShapeRate.coeff_curve_jet,
      `Polygon.Tail.line_rates, `Polygon.ShapeRate.polygon_jet_expansion]),
    (`Polygon.ShapeRate.geometric_jet_span, [`Polygon.Tail.line_rates,
      `Polygon.ShapeRate.polygon_jet_span, `Polygon.JetSpan.polygon_classes]),
    (`Polygon.two_mode_diameter, [`Polygon.Trials.sine_test, `Polygon.Trials.localize_slab,
      `Polygon.Trials.two_copies]),
    (`Polygon.two_mode_compact, [`Polygon.two_mode_diameter, `Polygon.Trials.Slab.sharp_width]),
    (`Polygon.block_complete, [`Polygon.two_mode_diameter, `Polygon.Trials.Slab.sharp_width])]
  for (t, required) in plans do
    unless idx.contains t do throw (IO.userError s!"Unknown target {t}")
    let mut seen : Std.HashSet Name := {}
    let mut mods : Std.HashSet Name := {}
    let mut stack := #[t]
    repeat
      if stack.isEmpty then break
      let n := stack.back!
      stack := stack.pop
      if seen.contains n then continue
      let some mod := idx[n]? | continue
      seen := seen.insert n
      mods := mods.insert mod
      let some ci := p.find? n | continue
      for c in ci.type.getUsedConstants do
        if idx.contains c then stack := stack.push c
      if let some e := ci.value? (allowOpaque := true) then
        for c in e.getUsedConstants do
          if idx.contains c then stack := stack.push c
    IO.println s!"{t}: {seen.size} constants in {mods.size} modules"
    for key in required do
      unless seen.contains key do throw (IO.userError s!"No dependency on {key} from {t}")
      IO.println s!"  uses {key}"
    if t == `Polygon.block_complete then
      for key in [passage, stationary] do
        IO.println s!"  depends on {key} = {seen.contains key}"
