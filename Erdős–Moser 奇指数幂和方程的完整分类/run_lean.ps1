param([Parameter(Mandatory=$true)][string]$Source,[string]$Name='candidate',[string]$Out='')
$ErrorActionPreference='Stop'
$caseRoot=$PSScriptRoot
$sharedRoot='E:\我的文件（Vibe Coding）\AI4MATH\小题狂练'
$leanPaths=@((Join-Path $caseRoot 'verification\overlay'),$caseRoot,(Join-Path $sharedRoot '_manager2\util-overlay'),(Join-Path $sharedRoot '_manager\fc\.lake\build\lib\lean'))
$leanPaths+=Get-ChildItem 'D:\LeanShared\lefttosolve-v4.33.1\packages' -Directory|ForEach-Object {Join-Path $_.FullName '.lake\build\lib\lean'}
$env:LEAN_PATH=$leanPaths -join ';'
$sourcePath=(Resolve-Path -LiteralPath $Source).Path
$hash=(Get-FileHash -LiteralPath $sourcePath -Algorithm SHA256).Hash
$runnerArgs=@((Join-Path $sharedRoot '_manager\lean_runner.py'),'--cwd',$caseRoot,'--log',(Join-Path $caseRoot ('verification\'+$Name+'.log')),'--timeout','300','--wait-timeout','1800','--dedupe-key',('admin4-016-'+$hash),'--lean','--','-DautoImplicit=false','-DrelaxedAutoImplicit=false')
if($Out){$runnerArgs+=@('-o',$Out)}
$runnerArgs+=$sourcePath
& 'D:\Anaconda3\envs\selfcontrol\python.exe' @runnerArgs
exit $LASTEXITCODE
