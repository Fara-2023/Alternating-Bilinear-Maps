if IsBoundGlobal("OnBreak") and IsReadOnlyGlobal("OnBreak") then MakeReadWriteGlobal("OnBreak"); fi;
OnBreak := function() Print("GAP_BREAK_LOOP\n"); FORCE_QUIT_GAP(3); end;

SizeScreen([100000, 24]);
Row := function(table, kv) local x; Print("ROW|", table); for x in kv do Print("|", x[1], "=", x[2]); od; Print("\n"); end;
Row("env_gap", [["gap_version", GAPInfo.Version]]);
for pk in ["smallgrp", "hap", "autpgrp", "polycyclic", "liealgdb"] do
  ok := LoadPackage(pk);
  v := InstalledPackageVersion(pk);
  if v = fail then v := "-"; fi;
  Row("env_pkg", [["package", pk], ["loaded", ok <> fail], ["version", v]]);
od;
if LoadPackage("smallgrp") <> fail then
  Row("env_smallgrp", [["order", "3^6"], ["in_library", SmallGroupsAvailable(3^6)]]);
  Row("env_smallgrp", [["order", "3^7"], ["in_library", SmallGroupsAvailable(3^7)]]);
  Row("env_smallgrp", [["order", "5^5"], ["in_library", SmallGroupsAvailable(5^5)]]);
  Row("env_smallgrp", [["order", "5^6"], ["in_library", SmallGroupsAvailable(5^6)]]);
  Row("env_smallgrp", [["order", "5^7"], ["in_library", SmallGroupsAvailable(5^7)]]);
fi;

Print("STAGE_COMPLETE\n");
QUIT;
