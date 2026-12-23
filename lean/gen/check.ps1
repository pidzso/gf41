# Check one Lean file of this folder at below-normal priority inside a Lake project with Mathlib;
# prints the output of Lean, the exit code and the time.
# usage: pwsh -File check.ps1 <path\File.lean> <Lake project folder>
param([string]$file, [string]$proj)
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
$src = (Resolve-Path $file).Path
$sw = [System.Diagnostics.Stopwatch]::StartNew()
$p = Start-Process -FilePath "lake" -ArgumentList @("env", "lean", "`"$src`"") -WorkingDirectory $proj -NoNewWindow -PassThru
try { $p.PriorityClass = 'BelowNormal' } catch {}
$p.WaitForExit()
$sw.Stop()
$code = $p.ExitCode
"exit=$code seconds=$([math]::Round($sw.Elapsed.TotalSeconds,1))"
