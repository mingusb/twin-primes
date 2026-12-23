// Serve only the static assets on loopback and test both GitHub URL layouts.
const { chromium }=require('playwright');
const fs=require('node:fs'),path=require('node:path'),http=require('node:http'),assert=require('node:assert/strict');
const root=path.resolve(__dirname,'../docs');
const types={html:'text/html; charset=utf-8',css:'text/css',svg:'image/svg+xml',js:'text/javascript'};
const site=http.createServer((req,res)=>{
 const name=new URL(req.url,'http://localhost/').pathname.replace(/^\/(?:twin-primes\/)?/,'')||'index.html';
 if(!/^[a-z]+\.(html|css|js|svg)$/.test(name)||!fs.existsSync(path.join(root,name)))return res.writeHead(404).end();
 res.writeHead(200,{'Content-Type':types[name.split('.').pop()]});res.end(fs.readFileSync(path.join(root,name)));
});
(async()=>{
 let browser;
 try {
  await new Promise(resolve=>site.listen(0,'127.0.0.1',resolve));
  browser=await chromium.launch({headless:true});
  for(const route of ['/','/twin-primes/']){
   const origin='http://127.0.0.1:'+site.address().port;
   const page=await browser.newPage(),errors=[];
   page.on('pageerror',e=>errors.push(e.message));
   page.on('response',r=>{if(!r.ok()||!r.url().startsWith(origin+route))errors.push(r.url());});
   await page.goto(origin+route);
   assert.equal(await page.locator('[data-bound]').count(),49);
   assert.match(await page.locator('#verdict').innerText(),/0.347164/);
   await page.locator('#trial-r').fill('0.40');
   assert.match(await page.locator('#target-m').innerText(),/11×/);
   await page.locator('#resetSheet').click();
   await page.locator('[data-tab="wheel"]').click();
   assert.match(await page.locator('#answer').innerText(),/380,250/);
   await page.locator('[data-tab="partners"]').click();
   await page.locator('[data-preset="0"]').click();
   assert.match(await page.locator('#explain').innerText(),/No room/);
   await page.locator('[data-preset="1"]').click();
   assert.match(await page.locator('#answer').innerText(),/0.347164/);
   assert.deepEqual(errors,[]);
   console.log('PASS',route);
   await page.close();
  }
 }finally{if(browser)await browser.close();site.close();}
})().catch(e=>{console.error(e);process.exitCode=1});
