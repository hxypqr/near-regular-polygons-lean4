import Lean
import Lean.Replay

/-! Replay all project declarations together into a mathlib-only environment. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← importModules #[{module := `Polygon}] {} 0
  let mut pending : Std.HashMap Name ConstantInfo := {}
  let mut modules : Nat := 0
  let mut helpers : Nat := 0
  for mod in project.header.moduleNames, data in project.header.moduleData do
    unless (`Polygon).isPrefixOf mod do continue
    modules := modules + 1
    for key in data.constNames do
      let some decl := project.find? key | throw (IO.userError s!"Cannot retrieve {key}")
      if (decl.isUnsafe || decl.isPartial) && key.toString.endsWith "._unsafe_rec" then
        -- The compiler adds executable recursion helpers. As in Lean.Replay,
        -- these are outside the logical environment used to check proofs.
        helpers := helpers + 1
        IO.println s!"Generated recursion helper {key}"
        continue
      if decl.isUnsafe || decl.isPartial || decl.isAxiom then
        throw (IO.userError s!"Unexpected declaration {key} (unsafe {decl.isUnsafe}, partial {decl.isPartial}, axiom {decl.isAxiom})")
      pending := pending.insert key decl
  let goal := `Polygon.inverse_problem
  for endpoint in #[goal, `Polygon.hear_near_regular,
      `Polygon.all_complete,
      `Polygon.all_rigidity,
      `Polygon.high_fixed,
      `Polygon.hexagon_all_complete,
      `Polygon.all_heat_range,
      `Polygon.all_germs,
      `Polygon.HeatJetSpan.all_degrees,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.hex_all_hits,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.physical_hits,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hex_hits,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hits,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.realizes,
      `Polygon.Transfer.NormalForm.Sectors.Hit.incidence,
      `Polygon.Transfer.NormalForm.Sectors.Hit.agree,
      `Polygon.Transfer.Shear.Core.Arms.all_hits,
      `Polygon.Transfer.Shear.Core.Arms.all_markings,
      `Polygon.support_complete, `Polygon.hexagon_support_complete,
      `Polygon.hits_complete,
      `Polygon.hexagon_hits_complete,
      `Polygon.time_complete,
      `Polygon.hexagon_time_complete,
      `Polygon.mass_complete,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.general_measured,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.hexagon_measured,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.tracked_general,
      `Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.tracked_hex,
      `Polygon.low_complete, `Polygon.triangle_exact_range,
      `Polygon.square_exact_range, `Polygon.joint_corner_counterexample,
      `Polygon.rank_complete, `Polygon.hexagon_complete, `Polygon.spatial_complete,
      `Polygon.block_complete, `Polygon.hexagon_block_complete,
      `Polygon.triangle_germs, `Polygon.square_germs, `Polygon.block_germs,
      `Polygon.HeatJetSpan.axis_span_with_constants, `Polygon.Sharp.Perimeter.heat_distinguishes,
      `Polygon.ShapeRate.curve_rate, `Polygon.ShapeRate.curve_expansion,
      `Polygon.ShapeRate.geometric_jet_span,
      `Polygon.two_mode_diameter, `Polygon.Trials.Slab.sharp_minimum_width, `Polygon.two_mode_compact,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.passage_packets,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.orbit_stationary,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.mobile_screen_packet,
      `Polygon.disk_complete, `Polygon.hexagon_disk_complete, `Polygon.core_complete,
      `Polygon.Transfer.NormalForm.Sectors.Mobile.Matching.compare,
      `Polygon.Transfer.NormalForm.Sectors.Mobile.smooth_cycles,
      `Polygon.mobile_complete, `Polygon.hexagon_mobile_complete, `Polygon.Transfer.CircuitFamily.frozen_error,
      `Polygon.Transfer.NormalForm.Sectors.Mesh.backTest, `Polygon.Transfer.NormalForm.Sectors.hexagon_registered_trace] do
    unless pending.contains endpoint do throw (IO.userError s!"Missing endpoint {endpoint}")
  IO.println s!"Replaying {pending.size} logical declarations from {modules} modules, excluding {helpers} generated helpers."
  let base ← importModules #[{module := `Mathlib}] {} 0
  for (name, _) in pending do
    if (base.toKernelEnv.find? name).isSome then throw (IO.userError s!"Already present {name}")
  let checked ← base.replay pending
  let kernel := checked.toKernelEnv
  for (name, original) in pending do
    let some rebuilt := kernel.find? name | throw (IO.userError s!"Missing after replay {name}")
    unless rebuilt.type == original.type do throw (IO.userError s!"Changed type after replay {name}")
  IO.println s!"Kernel replay into mathlib succeeded, including {goal}."
